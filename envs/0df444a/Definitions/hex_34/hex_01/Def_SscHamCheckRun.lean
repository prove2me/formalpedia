-- Prove2me | Definitions.hex_34.hex_01.Def_SscHamCheckRun
-- name    : SscHamCheckRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:42:29.529225+00:00
-- url     : https://prove2.me/theorems/34011a79-25fa-5260-9e51-96bc900a7352
-- title:
--   The machine for the boundary membership query
-- statement:
--   Analyze the transitions and tape interval of both scans and the connectivity checks.

import Definitions.hex_77.hex_d7.Def_SscHamCheck
import Definitions.hex_b7.hex_bf.Def_SscWordQuery

namespace Ssc.HamCheckRun

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask CoverQueryTask CoverTests

def env (ctx s : List Bool) := rawWords ctx s []
def innerWidth (memo : List Bool) := HamCheck.competitorWidth (entry (entry memo 0) 0) (entry (entry memo 0) 1)
def outerWidth (e : List Bool) := HamCheck.colorWidth (entry e 0) (entry e 1)
def innerAsk (memo w : List Bool) :=
  let ctx := entry (entry memo 0) 0
  let s := entry (entry memo 0) 1
  HamCompetitor.bad ctx s (HamCompetitor.mask (HamMasks.mSize ctx) (HamCheck.card ctx s) w) (entry memo 1)

variable {b : ℕ} {x y : Store b→List Bool}
noncomputable def cardCode (C : Routine x) (S : Routine y) : Number (fun s=>HamCheck.card (x s) (y s)) :=
  ones S (HamMasks.mCode C)
noncomputable def innerWidthCode (alu : BinaryMagnitude.Sound) : Number (fun s : State=>innerWidth (s 0)) :=
  let e := arg (argument (0:Fin 3)) 0
  let ctx := arg e 0
  BlockDigits.widthCode alu (HamMasks.mCode ctx) (cardCode ctx (arg e 1))
noncomputable def outerWidthCode : Number (fun s : State=>outerWidth (s 0)) :=
  let e := argument (0:Fin 3)
  HamColorWords.widthCode (HamColorGraph.countCode (arg e 0) (arg e 1))
noncomputable def innerAskCode (alu : BinaryMagnitude.Sound) : Truth (fun s : State=>innerAsk (s 0) (s 1)) :=
  let memo := argument (0:Fin 3)
  let e := arg memo 0
  let ctx := arg e 0
  let sub := arg e 1
  HamCompetitor.badCode ctx sub (HamCompetitor.maskCode alu (HamMasks.mCode ctx) (cardCode ctx sub) (argument 1)) (arg memo 1)

def enter (s : State) := threeWords (rawWords (s 0) (s 1) (s 2)) [] [false]
def leave (s : State) :=
  let e := entry (s 0) 0
  let w := entry (s 0) 1
  let ctx := entry e 0
  let mask := entry e 1
  threeWords e w [BinaryMagnitude.top (entry (s 0) 2) || (HamColorGraph.good ctx mask mask w && !BinaryMagnitude.top (s 2))]
def enterCode : Columns enter := arguments (triple (argument 0) (argument 1) (argument 2)) (literal []) (literal [false])
noncomputable def leaveCode : Columns leave :=
  let m := argument (0:Fin 3)
  let e := arg m 0
  let w := arg m 1
  let mask := arg e 1
  let good := HamColorGraph.check (arg e 0) mask mask w
  arguments e w (disj (BinaryMagnitude.front (arg m 2)) (conj good (neg (BinaryMagnitude.front (argument 2)))))

def opening (s : State) := threeWords (env (s 0) (s 1)) [] [false]
def finish (s : State) :=
  let ctx := entry (s 0) 0
  let mask := entry (s 0) 1
  threeWords ctx [if HamColorGraph.sizeOf ctx mask=0 then true else HamMasks.valid ctx mask && BinaryMagnitude.top (s 2)] []
def openCode : Columns opening := arguments (triple (argument 0) (argument 1) (literal [])) (literal []) (literal [false])
noncomputable def endCode : Columns finish := by
  let ctx := arg (argument (0:Fin 3)) 0
  let mask := arg (argument (0:Fin 3)) 1
  let empty := eqTest (HamColorGraph.countCode ctx mask) (constant 0)
  let valid := conj (HamMasks.validCode ctx mask) (BinaryMagnitude.front (argument (2:Fin 3)))
  let final_ := whenTrue empty (literal [true]) valid
  apply arguments ctx (final_.convert ?_) (literal [])
  intro x;dsimp only;split <;> simp_all

noncomputable def inner (alu : BinaryMagnitude.Sound) := WordQuery.existsProgram innerWidth (innerWidthCode alu) innerAsk (innerAskCode alu)
noncomputable def visit (alu : BinaryMagnitude.Sound) := WordQuery.around enterCode leaveCode (inner alu)
noncomputable def scan (alu : BinaryMagnitude.Sound) := QuantifiedScan.program outerWidth outerWidthCode (visit alu)
noncomputable def program (alu : BinaryMagnitude.Sound) := WordQuery.around openCode endCode (scan alu)

theorem memoWidth (ctx mask w a : List Bool) : innerWidth (rawWords (env ctx mask) w a)=HamCheck.competitorWidth ctx mask := by
  simp only [innerWidth,env,atZero,atOne]
theorem memoAsk (ctx mask w a : List Bool) : innerAsk (rawWords (env ctx mask) w a)=
    fun v=>HamCompetitor.bad ctx mask (HamCompetitor.mask (HamMasks.mSize ctx) (HamCheck.card ctx mask) v) w := by
  funext v;simp only [innerAsk,env,atZero,atOne]

theorem visitor (alu : BinaryMagnitude.Sound) : ∃d,∀{B} (ctx mask cols : List Bool) (a : Bool),2≤B →
    Fits (threeWords (env ctx mask) cols [a]) B →
    Executes (visit alu) d B (2^HamCheck.competitorWidth ctx mask) (threeWords (env ctx mask) cols [a])
      (threeWords (env ctx mask) cols [a || HamCheck.accepted ctx mask cols]) := by
  obtain ⟨e,search⟩ := WordQuery.existsRun innerWidth (innerWidthCode alu) innerAsk (innerAskCode alu)
  obtain ⟨d,wrapped⟩ := WordQuery.wrap enterCode leaveCode (inner alu) e
  refine ⟨d,?_⟩
  intro B ctx mask cols a big fit
  let m := rawWords (env ctx mask) cols [a]
  let bad := HamCheck.rejected ctx mask cols
  let stop := threeWords m [] [bad]
  have eq : leave stop=threeWords (env ctx mask) cols [a || HamCheck.accepted ctx mask cols] := by
    simp only [leave,stop,m,threeWords,Matrix.cons_val_zero,Matrix.cons_val_two,atZero,atOne,atTwo,HamCheck.accepted,env]
    rfl
  rw [←eq]
  apply wrapped _ stop big (Nat.two_pow_pos _) fit
  intro H hB fits
  have mf : m.length≤H := fits 0
  have call := search m (big.trans hB) mf
  rw [show innerWidth m=HamCheck.competitorWidth ctx mask from memoWidth ..,show innerAsk m=_ from memoAsk ctx mask cols [a]] at call
  exact ⟨call,RecursiveDriver.fit3 mf (Nat.zero_le _) (by simp;omega)⟩

theorem run (alu : BinaryMagnitude.Sound) : ∃d,∀{B} (ctx mask : List Bool),2≤B → Fits (threeWords ctx mask []) B →
    Executes (program alu) d B (2^(HamCheck.colorWidth ctx mask+HamCheck.competitorWidth ctx mask))
      (threeWords ctx mask []) (threeWords ctx [HamCheck.member ctx mask] []) := by
  obtain ⟨v,visit_⟩ := visitor alu
  obtain ⟨e,fold⟩ := WordQuery.scan outerWidth outerWidthCode (visit alu) v
  obtain ⟨d,complete⟩ := WordQuery.wrap openCode endCode (scan alu) e
  refine ⟨d,?_⟩
  intro B ctx mask big fit
  let m := env ctx mask
  let W := HamCheck.colorWidth ctx mask
  let q := HamCheck.competitorWidth ctx mask
  let seen := QuantifiedScan.seen (HamCheck.accepted ctx mask) W false
  let stop := threeWords m [] [seen (2^W)]
  have value : finish stop=threeWords ctx [HamCheck.member ctx mask] [] := by
    simp only [finish,stop,m,env,threeWords,Matrix.cons_val_zero,Matrix.cons_val_two,atZero,atOne,HamCheck.member];rfl
  rw [←value,pow_add]
  apply complete _ stop big (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) fit
  intro H hB initial
  have mf : m.length≤H := initial 0
  have size : outerWidth m=W := by simp only [outerWidth,m,env,atZero,atOne,W]
  have trace := fold (fee:=2^q) m (fun j=>[seen j]) (big.trans hB) mf (Nat.two_pow_pos _) (fun _ _=>by simp;omega) (by
    intro A large bits j hj
    have cw : (AssignmentTask.cursor (outerWidth m) j).length=outerWidth m := ChunkChoice.width ..
    have path := visit_ ctx mask (AssignmentTask.cursor (outerWidth m) j) (seen j) ((big.trans hB).trans large)
      (RecursiveDriver.fit3 (mf.trans large) (cw.le.trans bits) (by simp;omega))
    rw [size] at path ⊢
    exact path)
  rw [size] at trace
  exact ⟨trace,RecursiveDriver.fit3 mf (Nat.zero_le _) (by simp;omega)⟩

end Ssc.HamCheckRun


