-- Prove2me | Definitions.hex_60.hex_c5.Def_SscHamWordFlood
-- name    : SscHamWordFlood
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:03.369736+00:00
-- url     : https://prove2.me/theorems/60c5c81e-41c1-512f-8e38-2cfda419c20f
-- title:
--   Connectivity on a physical tape
-- statement:
--   Bounded iterations of a word program decide connectivity of a directed arc set viewed as undirected.

import Definitions.hex_31.hex_0d.Def_SscHamDecision
import Definitions.hex_14.hex_2e.Def_SscCoverTests
import Definitions.hex_00.hex_70.Def_SscWordFold

namespace Ssc.HamWordFlood

open D1 WordCode WordFunction SetMask TapeTask CoverMasks

def initialSet (t r : ℕ) := make t (fun j=>decide (j=r))
def step (t : ℕ) (data prev : List Bool) := make t (fun y=>
  atBit prev y || decide (0<tally t (fun x=>atBit prev x && (atBit (row data x) y || atBit (row data y) x))))
def stage (s : Store 5) := step (s 2).length (s 3) (s 1)
def run (s : State) := WordFold.run stage s (initialSet (s 0).length (s 2).length) (s 0).length (s 0).length
def connected (s : State) := decide (tally (s 0).length (atBit (run s))=(s 0).length)

variable {b : ℕ} {t r : Store b→ℕ} {v d : Store b→List Bool}

noncomputable def initialCode (T : Number t) (R : Number r) : Routine (fun s=>initialSet (t s) (r s)) := by
  apply (tab (eqTest (headIndex b) (lift R)) T).convert
  intro s; simp only [initialSet,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def stepCode (T : Number t) (D : Routine d) (V : Routine v) : Routine (fun s=>step (t s) (d s) (v s)) := by
  let y := headIndex b
  let x := headIndex (b+1)
  let m := lift (lift D)
  let arc := disj (get (indexWord m x) (lift y)) (get (indexWord m (lift y)) x)
  let from_ := any (conj (get (lift (lift V)) x) arc) (lift T)
  apply (tab (disj (get (lift V) y) from_) T).convert
  intro s
  simp only [step,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def routine : Routine run :=
  let T := size (argument (0:Fin 3))
  let S := stepCode (size (argument (2:Fin 5))) (argument 3) (argument 1)
  WordFold.routine S (initialCode T (size (argument 2))) T T

noncomputable def test : Truth connected := eqTest (ones routine (size (argument 0))) (size (argument 0))

theorem expansion {t : ℕ} (e : Fin t→Fin t→Bool) (data : List Bool)
    (mat : ∀x y : Fin t,atBit (row data x.val) y.val=e x y) (S : Finset (Fin t)) :
    step t data (write S)=write (HamCuts.expand e S) := by
  apply same
  intro y
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,written,decide_eq_true_eq,tallyPos,HamCuts.expand,Finset.mem_union,
    Finset.mem_filter,Finset.mem_univ,true_and]
  apply or_congr_right
  apply exists_congr
  intro x
  simp only [Bool.and_eq_true,written,decide_eq_true_eq,Bool.or_eq_true,mat]

theorem correct {t : ℕ} (e : Fin t→Fin t→Bool) (data : List Bool)
    (mat : ∀x y : Fin t,atBit (row data x.val) y.val=e x y) (root : Fin t) :
    connected (threeWords (natWord t) data (natWord root.val))=HamCuts.connectTest e root := by
  let s := threeWords (natWord t) data (natWord root.val)
  let path := fun i=>write (HamCuts.flood e root i)
  have eq : run s=path t := by
    have first : initialSet t root.val=path 0 := by
      apply same
      intro y
      simp only [HamCuts.flood,Finset.mem_singleton,Fin.val_inj]
    have trace := WordFold.trace stage s path t t
      (fun i _=>by change step (natWord t).length data (path i)=path (i+1); rw [lengthNat];exact expansion e data mat _)
      (fun i _=>by simp [path,write])
    change WordFold.run stage s (initialSet (natWord t).length (natWord root.val).length) (natWord t).length (natWord t).length=_
    rw [lengthNat,lengthNat,first];exact trace
  change decide (tally (natWord t).length (atBit (run s))=(natWord t).length)=_
  rw [lengthNat,eq]
  have card := tallyCard (n:=t) (atBit (path t)) (HamCuts.flood e root t) (fun i=>by simp [path,written])
  rw [card]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,HamCuts.connectTest,Fintype.card_fin]
  simpa only [Fintype.card_fin] using (Finset.card_eq_iff_eq_univ (HamCuts.flood e root t))

theorem relabel {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (v : Fin t≃V) (e : V→V→Bool) (a : Fin t) :
    HamCuts.connectTest (fun x y=>e (v x) (v y)) a=HamCuts.connectTest e (v a) := by
  let E := fun x y : Fin t=>e (v x) (v y)
  have points (j : ℕ) (x : Fin t) : x∈HamCuts.flood E a j ↔ v x∈HamCuts.flood e (v a) j := by
    induction j generalizing x with
    | zero => simp [HamCuts.flood]
    | succ j ih =>
      simp only [HamCuts.flood,HamCuts.expand,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [ih]
      apply or_congr_right
      constructor
      · rintro ⟨b,old,edge⟩;exact ⟨v b,(ih _).1 old,edge⟩
      · rintro ⟨b,old,edge⟩;obtain ⟨y,rfl⟩ := v.surjective b;exact ⟨y,(ih _).2 old,edge⟩
  have size : Fintype.card V=t := by simpa using (Fintype.card_congr v).symm
  apply Bool.eq_iff_iff.mpr
  simp only [HamCuts.connectTest,decide_eq_true_eq,Fintype.card_fin,size,Finset.eq_univ_iff_forall]
  exact ⟨fun h x=>by obtain ⟨y,rfl⟩ := v.surjective x;exact (points t y).1 (h _),fun h x=>(points t x).2 (h _)⟩

end Ssc.HamWordFlood


