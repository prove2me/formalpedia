-- Prove2me | Definitions.hex_9b.hex_d0.Def_SscCoverMinimum
-- name    : SscCoverMinimum
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:35:22.355555+00:00
-- url     : https://prove2.me/theorems/9bd08ba8-697f-59c9-be38-c57959ada33f
-- title:
--   Minimum over a stream of guesses
-- statement:
--   Relate the current optimum to accepted tuples, including infeasibility and the empty universe.

import Definitions.hex_0f.hex_96.Def_SscCoverNative

namespace Ssc.CoverMinimum

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask

variable {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z)

def cursor (n z j : ℕ) := AssignmentTask.cursor (CoverGuess.width n z) j
noncomputable def seen (a : ℕ) : ℕ→ℕ
  | 0 => a
  | j+1 => CoverNative.update sets hz (cursor n z j) (seen a j)

theorem step (w : List Bool) (a r : ℕ) :
    CoverNative.update sets hz w a≤r ↔ a≤r ∨ CoverScore.accepted sets hz w ∧ CoverScore.amount (CoverScore.key sets z w)≤r := by
  unfold CoverNative.update CoverScore.accepted
  cases eq : CoverValidity.valid (CoverScore.key sets z w) <;>
    by_cases sat : 0<PredicateNetwork.count CoverGate.gate (CoverScore.input sets hz w) <;> simp [eq,sat,min_le_iff]

theorem bounded (a j : ℕ) : seen sets hz a j≤a := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (step sets hz _ _ _).2 (.inl ih)

theorem minimum (a r t : ℕ) : seen sets hz a t≤r ↔ a≤r ∨
    ∃j<t,CoverScore.accepted sets hz (cursor n z j) ∧ CoverScore.amount (CoverScore.key sets z (cursor n z j))≤r := by
  induction t with
  | zero => simp [seen]
  | succ t ih =>
    rw [seen,step,ih]
    constructor
    · rintro ((x|⟨j,hj,c⟩)|c)
      · exact Or.inl x
      · exact Or.inr ⟨j,by omega,c⟩
      · exact Or.inr ⟨t,by omega,c⟩
    · rintro (x|⟨j,hj,c⟩)
      · exact Or.inl (.inl x)
      · by_cases eq : j=t
        · exact Or.inr (eq ▸ c)
        · exact Or.inl (.inr ⟨j,by omega,c⟩)

def finalValue (n v : ℕ) := if v≤n then true::List.replicate v false else []
def budget {n m : ℕ} (sets : Fin m→Finset (Fin n)) (r : ℕ) := ∃S : Finset (Fin m),covered sets S=Finset.univ ∧ S.card≤r

theorem trim (n m : ℕ) (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (h : covered sets S=Finset.univ) :
    ∃T⊆S,covered sets T=Finset.univ ∧ T.card≤n := by
  classical
  have choose (u : Fin n) : ∃i∈S,u∈sets i := Finset.mem_biUnion.mp (show u∈covered sets S from by rw [h]; exact Finset.mem_univ _)
  choose owner used hit using choose
  let T := Finset.univ.image owner
  refine ⟨T,?_,?_,Finset.card_image_le.trans_eq (by simp)⟩
  · intro i hi; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi; exact used u
  · apply Finset.eq_univ_of_forall
    intro u; exact Finset.mem_biUnion.mpr ⟨owner u,Finset.mem_image_of_mem owner (Finset.mem_univ _),hit u⟩

theorem answer {n m : ℕ} (sets : Fin m→Finset (Fin n)) (v : ℕ) (agrees : ∀r≤n,v≤r ↔ budget sets r) :
    coverAnswer sets (finalValue n v) := by
  by_cases small : v≤n
  · obtain ⟨S,hS,c⟩ := (agrees v small).1 le_rfl
    have minimal (T : Finset (Fin m)) (ok : covered sets T=Finset.univ) : v≤T.card := by
      by_cases smallT : T.card≤n
      · exact (agrees _ smallT).2 ⟨T,ok,le_rfl⟩
      · omega
    have eq := Nat.le_antisymm c (minimal S hS)
    exact Or.inr ⟨S,hS,by simp [finalValue,small,eq],fun T h=>eq ▸ minimal T h⟩
  · refine Or.inl ⟨by simp [finalValue,small],?_⟩
    intro S ok
    obtain ⟨T,_,equal,limit⟩ := trim n m sets S ok
    exact small ((agrees n le_rfl).2 ⟨T,equal,limit⟩)

end Ssc.CoverMinimum


