-- Prove2me | solution 1 for DecompCommonAgency.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:19.454847+00:00
-- url     : https://prove2.me/submissions/8c0659fa-a95e-4c95-bc0a-ae15c67f53ef

import Mathlib
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem solution {r : ℕ} (B : BundlingModel r)
    (hincreasing : ∀ q : Bundle r × Bundle r,
      StrictMonoOn (B.gross q) (Icc B.lower B.upper))
    (hfirst : ∀ b1 : Bundle r,
      MDStar B b1 ∧
      (∀ b, virtualSurplus B (b1, b) B.lower ≤
        virtualSurplus B (b1, bundleComplement b1) B.lower) ∧
      (∀ b, virtualSurplus B (b1, b) B.lower =
          virtualSurplus B (b1, bundleComplement b1) B.lower →
        b = bundleComplement b1) ∧
      (∀ b, ¬ bundleComplement b1 ⊆ b →
        B.gross (b1, b) B.upper < B.gross (b1, bundleComplement b1) B.upper))
    (hsecond : ∀ b2 : Bundle r, ∀ t ∈ Icc B.lower B.upper,
      (∀ b, B.gross (b, b2) t ≤ B.gross (bundleComplement b2, b2) t) ∧
      (∀ b, virtualSurplus B (b, b2) t ≤
        virtualSurplus B (bundleComplement b2, b2) t) ∧
      StrictMonoOn (virtualSurplus B (bundleComplement b2, b2))
        (Icc B.lower B.upper))
    (hsym : PartitionSymmetric B) :
    ∀ b : Bundle r, ∃ p tstar : ℝ, ∃ M : Finset (Contract r),
      tstar ∈ Icc B.lower B.upper ∧ IsBundleMenu B M ∧
      IsBundlingP2IInduced B {(b, p)} M ∧
      IsNestedOrTreeRooted (M.image Prod.fst) (bundleComplement b) ∧
      HasMinimumPrice M p ∧
      p = B.gross (b, bundleComplement b) tstar / 2 ∧
      B.gross (b, bundleComplement b) tstar / 2 =
        (1 - B.F tstar) / B.density tstar *
          B.grossDeriv (b, bundleComplement b) tstar := by
  letI := B.prior_probability
  have hu : B.upper ∈ Icc B.lower B.upper := ⟨B.lower_le_upper, le_rfl⟩
  have htop : B.prior (Iic B.upper) = 1 := le_antisymm prob_le_one <| by
    rw [← B.prior_supported]
    exact measure_mono Icc_subset_Iic_self
  have hm : IsLocalMax B.F B.upper := by
    apply Eventually.of_forall
    intro x
    change B.F x ≤ B.F B.upper
    rw [B.cdf_eq, B.cdf_eq, htop]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  exact ((B.density_pos _ hu).ne' (hm.hasDerivAt_eq_zero (B.density_deriv _ hu))).elim
