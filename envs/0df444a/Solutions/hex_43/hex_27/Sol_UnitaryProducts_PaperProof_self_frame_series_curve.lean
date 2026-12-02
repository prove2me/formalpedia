-- Prove2me | solution 1 for UnitaryProducts.PaperProof.self_frame_series_curve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:10.158573+00:00
-- url     : https://prove2.me/submissions/089d3ea5-5225-4117-98a1-15ae38ec0e00

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_44.hex_f2.Thm_UnitaryProducts_PaperProof_centeredDuhamel_add_commutator
public import Theorems.hex_37.hex_2b.Thm_UnitaryProducts_PaperProof_frameBound_sub_zero_nonneg
public import Theorems.hex_7d.hex_8f.Thm_UnitaryProducts_PaperProof_frame_series_derivative_bound
public import Theorems.hex_72.hex_f6.Thm_UnitaryProducts_PaperProof_general_series_bound
public import Theorems.hex_5a.hex_d3.Thm_UnitaryProducts_PaperProof_hasDerivWithinAt_frameOp
public import Theorems.hex_18.hex_29.Thm_UnitaryProducts_PaperProof_norm_centeredDuhamel
public import Theorems.hex_50.hex_4d.Thm_UnitaryProducts_PaperProof_norm_centeredRemainder_le
public import Theorems.hex_df.hex_22.Thm_UnitaryProducts_PaperProof_norm_unifiedFrameError_split_le
public import Theorems.hex_09.hex_1c.Thm_UnitaryProducts_PaperProof_self_frame_series_contDiffOn
public import Theorems.hex_b9.hex_a3.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_norm_le
public import Theorems.hex_94.hex_ab.Thm_UnitaryProducts_hasFDerivAt_evol_one
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Ω : ℝ → 𝕄} {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hΩ : IsTimeDepHamiltonian Ω)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 2 Ω (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (derivWithin Ω (Icc (0 : ℝ) 1) s))
      (Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (‖derivWithin (fun t ↦ frameOp (Ω t) (derivWithin Ω (Icc (0 : ℝ) 1) t))
        (Icc (0 : ℝ) 1) s‖ ≤
        frameBound w * ‖derivWithin (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s‖ +
          2 * frameLip w * ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ ^ 2) ∧
      (‖derivWithin (fun t ↦ frameOp (Ω t) (derivWithin Ω (Icc (0 : ℝ) 1) t))
        (Icc (0 : ℝ) 1) s‖ ≤
        frameBound w * ‖derivWithin (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s‖ +
          2 * frameLip w * ‖derivWithin (fun t ↦ evol (Ω t) 1) (Icc (0 : ℝ) 1) s‖ *
            ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ +
          (frameBound w - frameBound 0) * ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hdim
  · have hz (X : Matrix (Fin 0) (Fin 0) ℂ) : X = 0 := Subsingleton.elim _ _
    refine ⟨contDiffOn_of_subsingleton, ?_⟩
    intro s _
    simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, le_refl, and_self]
  · letI : NeZero d := ⟨hdim.ne'⟩
    -- The uniformly convergent derivative series supplies continuous differentiability.
    refine ⟨self_frame_series_contDiffOn hw hΩ hwidth hcΩ, ?_⟩
    intro s hs
    let K := Icc (0 : ℝ) 1
    let D := derivWithin Ω K s
    let Dd := derivWithin (derivWithin Ω K) K s
    have hcD : ContDiffOn ℝ 1 (derivWithin Ω K) K :=
      hcΩ.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    have hdΩ := (hcΩ.differentiableOn (by norm_num) s hs).hasDerivWithinAt
    have hdD := (hcD.differentiableOn (by norm_num) s hs).hasDerivWithinAt
    have ha : ‖I • adL (Ω s)‖ < 2 * π := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (show ‖adL (Ω s)‖ ≤ w by
        simpa only [pow_one] using ad_power_norm_le (hΩ s hs) (hwidth s hs) 1).trans_lt hw
    have hder := (hasDerivWithinAt_frameOp hdΩ hdD ha).derivWithin
      (uniqueDiffOn_Icc_zero_one s hs)
    have hinput : ‖frameOp (Ω s) Dd‖ ≤ frameBound w * ‖Dd‖ :=
      general_series_bound frame_nonnegativeSeries (hΩ s hs) hw0 hw (hwidth s hs) Dd
    have hbase := (norm_add_le (unifiedFrameError (Ω s) D D) (frameOp (Ω s) Dd))
    -- Case (i) specializes the general derivative bound to the input Ω'.
    have hfirst := frame_series_derivative_bound hdΩ hdD
      (uniqueDiffOn_Icc_zero_one s hs) (hΩ s hs) hw0 hw (hwidth s hs)
    -- Case (ii) uses the same split with the centered integral decomposition.
    have hsplit := norm_unifiedFrameError_split_le (hΩ s hs) hw0 hw (hwidth s hs)
      D (centeredDuhamel (Ω s) D) (centeredRemainder (Ω s) D)
      (centeredDuhamel_add_commutator (Ω s) D)
    have hsecond : ‖unifiedFrameError (Ω s) D D‖ ≤
        2 * frameLip w * ‖evolDeriv (Ω s) D‖ * ‖D‖ +
          (frameBound w - frameBound 0) * ‖D‖ ^ 2 := by
      have htail := frameBound_sub_zero_nonneg hw0 hw
      have hB := norm_centeredRemainder_le (hΩ s hs) D
      rw [norm_centeredDuhamel (hΩ s hs)] at hsplit
      refine hsplit.trans ?_
      calc
        _ ≤ 2 * frameLip w * ‖evolDeriv (Ω s) D‖ * ‖D‖ +
            4 * (frameBound w - frameBound 0) * (‖D‖ / 4) * ‖D‖ := by gcongr
        _ = _ := by ring
    have hExp := ((hasFDerivAt_evol_one (hΩ s hs)).restrictScalars ℝ).comp_hasDerivWithinAt s hdΩ
    have hX := hExp.derivWithin (uniqueDiffOn_Icc_zero_one s hs)
    change derivWithin (fun t ↦ evol (Ω t) 1) K s = evolDeriv (Ω s) D at hX
    constructor
    · simpa only [D, Dd, K, pow_two, mul_assoc] using hfirst
    · rw [hder, hX]
      exact hbase.trans ((add_le_add hsecond hinput).trans_eq (by dsimp [D, Dd, K]; ring))
end UnitaryProducts.PaperProof
