-- Prove2me | Definitions.hex_f1.hex_02.Def_SscTourCall
-- name    : SscTourCall
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:42:26.949323+00:00
-- url     : https://prove2.me/theorems/f102bae5-e249-5193-be1b-b2545ccf828b
-- title:
--   Executing an independently charged branch
-- statement:
--   Retain the input to a subroutine during a branching scan and accumulate its Boolean answer.

import Definitions.hex_0b.hex_e0.Def_SscCoverVisit
import Definitions.hex_b7.hex_bf.Def_SscWordQuery

namespace Ssc.TourCall

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask CoverQueryTask CoverTests

variable (child : List Bool→List Bool→List Bool) (C : Routine (fun s : State=>child (s 0) (s 1)))
def prepare (s : State) := threeWords (framed (child (s 0) (s 1)) (framed (s 0) (s 1))) [] (s 2)
def inCode : Columns (prepare child) :=
  arguments (framedWord C (framedWord (argument 0) (argument 1))) (literal []) (argument 2)
def program (P : Program) := invoke (inCode child C) CoverVisit.outCode P

theorem setup (e mask a : List Bool) : prepare child (threeWords e mask a)=
    TapeCall.wrapped (threeWords (child e mask) [] a) (framed e mask) := by funext i;fin_cases i <;> rfl

theorem run (P : Program) (d : ℕ) : ∃e,∀{B fee : ℕ} (ctx guess : List Bool) (a out : Bool),2≤B → 0<fee →
    Fits (threeWords ctx guess [a]) B →
    (∀H,B≤H → (child ctx guess).length≤H → Executes P d H fee
      (threeWords (child ctx guess) [] [a]) (threeWords (child ctx guess) [] [out])) →
    Executes (program child C P) e B fee (threeWords ctx guess [a]) (threeWords ctx guess [out]) := by
  obtain ⟨k,bound⟩ := NetworkCall.fieldsBound (inCode child C)
  obtain ⟨e,call⟩ := invokeRun (inCode child C) CoverVisit.outCode P d
  refine ⟨(k+2)*e,?_⟩
  intro B fee ctx guess a out big positive fit exec
  let slim := child ctx guess
  let memo := framed ctx guess
  let H := B^(k+2)
  obtain ⟨slack,wide⟩ := NetworkCall.space (k:=k) big
  change B^k+2≤H at slack;change B≤H at wide
  have f := bound B (threeWords ctx guess [a]) big fit
  have packLen : (framed slim memo).length≤B^k := f 0
  have actual := packLen
  rw [DirectoryBudget.frameLength] at actual
  have high := big.trans wide
  have xf : Fits (threeWords slim [] [a]) H := RecursiveDriver.fit3 (by omega) (Nat.zero_le _) (by simp;omega)
  have yf : Fits (threeWords slim [] [out]) H := RecursiveDriver.fit3 (by omega) (Nat.zero_le _) (by simp;omega)
  have path := call (threeWords ctx guess [a]) (threeWords slim [] [a]) (threeWords slim [] [out]) memo high positive
    (fits_mono fit wide) xf yf (fitsWrapped _ _ xf (by change (framed slim memo).length≤H;omega))
    (fitsWrapped _ _ yf (by change (framed slim memo).length≤H;omega)) (by omega) (setup child ..) (exec H wide (by change slim.length≤H;omega))
  rw [CoverVisit.close] at path
  exact rescale path

abbrev Width (w : List Bool→ℕ) := Number (fun s : State=>w (s 0))
def anyAnswer (width : ℕ) (value : List Bool→Bool) := QuantifiedScan.seen value width false (2^width)

theorem answerIff (w : ℕ) (value : List Bool→Bool) : anyAnswer w value=true ↔ ∃i<2^w,value (AssignmentTask.cursor w i)=true := by
  have loop (j : ℕ) : QuantifiedScan.seen value w false j=true ↔ ∃i<j,value (AssignmentTask.cursor w i)=true := by
    induction j with
    | zero => simp [QuantifiedScan.seen]
    | succ j ih =>
      rw [QuantifiedScan.seen,Bool.or_eq_true,ih]
      constructor
      · rintro (⟨i,hi,e⟩|e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨j,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases eq : i=j
        · exact Or.inr (eq ▸ e)
        · exact Or.inl ⟨i,by omega,e⟩
  exact loop _

theorem scan (w : List Bool→ℕ) (W : Width w) (P : Program) (d : ℕ) :
    ∃e,∀{B fee : ℕ} (ctx : List Bool) (seed : Bool) (v : List Bool→Bool),2≤B → ctx.length≤B → 0<fee →
      (∀H,B≤H → w ctx≤H → ∀j<2^w ctx,∀a : Bool,let guess := AssignmentTask.cursor (w ctx) j
        Executes P d H fee (threeWords ctx guess [a]) (threeWords ctx guess [a || v guess])) →
      Executes (QuantifiedScan.program w W P) e B (2^w ctx*fee)
        (threeWords ctx [] [seed]) (threeWords ctx [] [seed || anyAnswer (w ctx) v]) := by
  obtain ⟨e,fold⟩ := WordQuery.scan w W P d
  refine ⟨e,?_⟩
  intro B fee ctx seed v big fit pos single
  let val (j : ℕ) := seed || QuantifiedScan.seen v (w ctx) false j
  let acc (j : ℕ) := [val j]
  have step (j : ℕ) : val (j+1)=(val j || v (AssignmentTask.cursor (w ctx) j)) := by simp only [val,QuantifiedScan.seen,Bool.or_assoc]
  have tr := fold ctx acc big fit pos (fun j _=>by simp [acc];omega) (by
    intro H hB hW j hj
    have seen := single H hB hW j hj (val j)
    simpa only [acc,step] using seen)
  simpa only [acc,val,QuantifiedScan.seen,Bool.or_false,anyAnswer] using tr

end Ssc.TourCall


