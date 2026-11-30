-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.factIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:06.305991+00:00
-- url     : https://prove2.me/submissions/13cff3df-0061-423e-bf1b-e55e9d072b0d

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {G : Type*} [Monoid G] [Finite G] (a : G), ∃ N : ℕ, IsIdempotentElem (a ^ N.factorial) ∧ ∀ j, N ≤ j → a ^ j.factorial = a ^ N.factorial := by
  intro G _ _ a
  obtain ⟨s, p, hp, h⟩ : ∃ s p : ℕ, 0 < p ∧ a ^ (s + p) = a ^ s := by
    obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
    rcases lt_or_gt_of_ne hmn with hl | hl
    · exact ⟨m, n - m, by omega, by rw [show m + (n - m) = n by omega]; exact h.symm⟩
    · exact ⟨n, m - n, by omega, by rw [show n + (m - n) = m by omega]; exact h⟩
  have h1 : ∀ m, s ≤ m → ∀ k, a ^ (m + p * k) = a ^ m := by
    intro m hm k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, show m + p * (k + 1) = (s + p) + (m - s + p * k) by rw [Nat.mul_succ]; omega, pow_add, h,
        ← pow_add]
      congr 1; omega
  have hs : s ≤ (s + p).factorial := le_trans (Nat.le_add_right _ _) (Nat.self_le_factorial _)
  obtain ⟨c, hc⟩ : p ∣ (s + p).factorial := Nat.dvd_factorial hp (Nat.le_add_left _ _)
  refine ⟨s + p, ?_, fun j hj => ?_⟩
  · show _ * _ = _
    rw [← pow_add]
    nth_rewrite 2 [hc]
    exact h1 _ hs c
  · obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hj
    have hd0 : d ≠ 0 := by rintro rfl; exact Nat.factorial_ne_zero j (by simpa using hd)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    rw [hd, Nat.mul_succ, add_comm]
    nth_rewrite 2 [hc]
    rw [mul_assoc]
    exact h1 _ hs _
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
