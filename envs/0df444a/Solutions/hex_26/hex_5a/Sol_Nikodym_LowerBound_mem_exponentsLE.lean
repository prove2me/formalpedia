-- Prove2me | solution 1 for Nikodym.LowerBound.mem_exponentsLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:38:46.619917+00:00
-- url     : https://prove2.me/submissions/1e0803ab-c03e-495f-ad5b-c3a616765360

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {α : Fin d →₀ ℕ} : α ∈ exponentsLE d t ↔ α.degree ≤ t := by
  simp only [exponentsLE, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true,
    Nat.lt_succ_iff, Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro h
    exact ⟨_, h, rfl⟩
end Nikodym.LowerBound
