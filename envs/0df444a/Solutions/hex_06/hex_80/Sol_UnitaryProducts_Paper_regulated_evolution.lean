-- Prove2me | solution 1 for UnitaryProducts.Paper.regulated_evolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:42.551234+00:00
-- url     : https://prove2.me/submissions/e79439cb-4f4d-41cd-9e6e-53af9cf16b3d

module
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Mathlib
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_96.hex_6a.Def_UnitaryProducts_Spectral_ProjectorDistance
public import Definitions.hex_c3.hex_49.Def_UnitaryProducts_Evolution_EnergyRescale
public import Definitions.hex_6f.hex_69.Def_UnitaryProducts_Evolution_UnitaryGenerators
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Theorems.hex_6e.hex_f9.Thm_UnitaryProducts_Paper_duhamel
public import Theorems.hex_ea.hex_3d.Thm_UnitaryProducts_evolution_eq_of_solves_off_countable
public import Theorems.hex_f3.hex_41.Thm_UnitaryProducts_exists_piecewise_evolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_d0.hex_97.Thm_UnitaryProducts_regulatedEvolution_hasDerivWithinAt
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
noncomputable section
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hHr : IsRegulated H 0 T) :
    ∃ U : ℝ → 𝕄, IsEvolution H U 0 T ∧
      (∀ V : ℝ → 𝕄, IsEvolution H V 0 T → EqOn V U (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ContinuousWithinAt H (Icc 0 T) t →
        HasDerivWithinAt U (-I • (H t * U t)) (Icc 0 T) t) ∧
      ∀ (τ : ℕ → ℝ) (A : ℕ → 𝕄) (n : ℕ), (∀ j, 0 < τ j) → UnitaryProducts.switchTime τ n = T →
        (∀ j < n, ∀ s ∈ Ioo (UnitaryProducts.switchTime τ j) (UnitaryProducts.switchTime τ (j+1)),
          H s = A j) →
        U T = UnitaryProducts.pieceProduct τ A n := by
  -- Existence: `regulatedEvolution` is chosen from `exists_evolution_of_regulated`; the
  -- uniqueness clause below shows that the choice does not matter.
  let U := UnitaryProducts.regulatedEvolution hT.le hHr hH
  have hu := (UnitaryProducts.exists_evolution_of_regulated hT.le hHr hH).choose_spec
  -- `U` is an evolution; its exceptional set is the countable set of discontinuities of `H`.
  have he : IsEvolution H U 0 T :=
    ⟨hu.1, hu.2.1, fun t ht ↦ (hu.2.2.1 t ht).1,
      {t ∈ Icc 0 T | ¬ ContinuousWithinAt H (Icc 0 T) t},
      UnitaryProducts.Regulated.countable_not_continuousWithinAt hHr hT.le, fun t ht hn ↦
        UnitaryProducts.regulatedEvolution_hasDerivWithinAt hT.le hHr hH ht
          (not_not.mp fun hc ↦ hn ⟨ht, hc⟩)⟩
  refine ⟨U, he, ?_, fun t ht hc ↦
    UnitaryProducts.regulatedEvolution_hasDerivWithinAt hT.le hHr hH ht hc, ?_⟩
  -- Uniqueness: restrict both evolutions to `[0,t]`; `duhamel` with the same generator `H` gives
  -- `‖V t - U t‖ ≤ ∫ ‖H - H‖ = 0`.
  · intro V hV t ht
    have restrict_evolution : ∀ W, IsEvolution H W 0 T → IsEvolution H W 0 t := by
      intro W hW
      obtain ⟨hc, h0, hunit, S, hS, hd⟩ := hW
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
      exact ⟨hc.mono hsub, h0, fun x hx ↦ hunit x (hsub hx), S, hS,
        fun x hx hn ↦ (hd x (hsub hx) hn).mono hsub⟩
    have hr : IsRegulated H 0 t := ⟨fun x hx ↦ hHr.1 x ⟨hx.1, hx.2.trans_le ht.2⟩,
      fun x hx ↦ hHr.2 x ⟨hx.1, hx.2.trans ht.2⟩⟩
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
      simpa only [sub_self, norm_zero, intervalIntegral.integral_zero] using
        duhamel ht.1 hr hr (restrict_evolution V hV) (restrict_evolution U he)))
  -- Piecewise-constant `H` (the recursion after the existence-and-uniqueness claim of §2.1): the
  -- glued evolution `V` of the
  -- pieces ends at the product, and it solves the same equation as `U` off a countable set, so
  -- `V = U` on `[0,T]` (`evolution_eq_of_solves_off_countable`).
  · intro τ A n hτ hTn hp
    obtain ⟨V, S, hVc, hV0, hend, hVd⟩ := UnitaryProducts.exists_piecewise_evolution hτ n hp
    obtain ⟨hUc, hU0, -, R, hR, hUd⟩ := he
    rw [hTn] at hend hVd
    have h := UnitaryProducts.evolution_eq_of_solves_off_countable (↑S) R S.countable_toSet hR hH
      hVc.continuousOn hUc hV0 hU0
      (fun t ht hn ↦ (hVd t (Ioo_subset_Icc_self ht) hn).hasDerivWithinAt)
      (fun t ht hn ↦ hUd t (Ioo_subset_Icc_self ht) hn)
    exact (h ⟨hT.le, le_rfl⟩).symm.trans hend
end UnitaryProducts.Paper
