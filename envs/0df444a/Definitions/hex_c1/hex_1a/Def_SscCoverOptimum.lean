-- Prove2me | Definitions.hex_c1.hex_1a.Def_SscCoverOptimum
-- name    : SscCoverOptimum
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:09.297393+00:00
-- url     : https://prove2.me/theorems/c11a9964-976a-579a-adee-dda7663fc3d9
-- title:
--   Minimum over the sparse restrictions
-- statement:
--   Express the value of the physical fold and characterize all budgets it meets.

import Definitions.hex_e7.hex_5b.Def_SscCoverRestrict
import Definitions.hex_9e.hex_a0.Def_SscCoverParameters

namespace Ssc.CoverOptimum

open D1 WordCode WordFunction CoverParameters

variable {n m : ℕ} (sets : Fin m→Finset (Fin n))
def parts (k : ℕ) := CoverStream.instances sets (ell n) (limit n m k)
noncomputable def visit (C : Finset (Fin m)) (a : ℕ) := CoverMinimum.seen (CoverRestrict.restricted sets C)
  (groupsPos n) a (2^CoverGuess.width n (groups n))
noncomputable def update (a : List Bool) (C : Finset (Fin m)) := natWord (visit sets C a.length)
noncomputable def value (xs : List (Finset (Fin m))) (a : ℕ) := xs.foldl (fun v C=>visit sets C v) a

theorem fold (xs : List (Finset (Fin m))) (a : ℕ) :
    xs.foldl (update sets) (natWord a)=natWord (value sets xs a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons C xs ih =>
    simp only [List.foldl_cons,update,lengthNat]
    exact ih _

theorem characterized (step : ∀C a r,visit sets C a≤r ↔ a≤r ∨ CoverMinimum.budget (CoverRestrict.restricted sets C) r)
    (xs : List (Finset (Fin m))) (a r : ℕ) :
    value sets xs a≤r ↔ a≤r ∨ ∃C∈xs,CoverMinimum.budget (CoverRestrict.restricted sets C) r := by
  induction xs generalizing a with
  | nil => simp [value]
  | cons C xs ih =>
    change value sets xs (visit sets C a)≤r ↔ _
    rw [ih,step]
    simp only [List.mem_cons,exists_prop]
    constructor
    · rintro ((h|h)|h)
      · exact Or.inl h
      · exact Or.inr ⟨C,Or.inl rfl,h⟩
      · obtain ⟨D,hD,h⟩ := h; exact Or.inr ⟨D,Or.inr hD,h⟩
    · rintro (h|⟨D,hD,h⟩)
      · exact Or.inl (Or.inl h)
      · rcases hD with rfl|hD
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨D,hD,h⟩


end Ssc.CoverOptimum


