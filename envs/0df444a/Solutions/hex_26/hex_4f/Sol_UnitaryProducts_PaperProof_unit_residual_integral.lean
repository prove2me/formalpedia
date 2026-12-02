-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unit_residual_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:19.995432+00:00
-- url     : https://prove2.me/submissions/4c246a48-a9cf-46b8-94fb-da75b64afde2

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_85.hex_8b.Thm_UnitaryProducts_PaperProof_uniform_aestronglyMeasurable_pieceResidual
public import Theorems.hex_10.hex_53.Thm_UnitaryProducts_PaperProof_uniform_residual_integral_of_profile
public import Theorems.hex_1b.hex_c4.Thm_UnitaryProducts_PaperProof_unitPhysicalResidual_profile_bound
public import Theorems.hex_f7.hex_7d.Thm_UnitaryProducts_PaperProof_unitPhysicalResidual_integral
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ} (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ‖Hd u - Hd s‖ ≤ M * |u - s|)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T T H hH w) :
    let R := uniformPieceResidual T T H (uniformCorrectionPiece T T H Hd hH)
    let c₀ := frameBound w-frameBound (w/2)/2
    IntervalIntegrable R volume 0 1 ∧
    IntervalIntegrable (fun s ↦ ‖R s‖) volume 0 1 ∧
    (∫ t in (0 : ℝ)..T, ‖unitPhysicalResidual T H Hd hH t‖) ≤
      (T : ℝ)/(T : ℝ)^2 * (M/24+(c₀/4+1/64)*((T : ℝ)/T)*L^2) := by
  intro R c₀
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [unitPhysicalResidual_integral hT H Hd hH]
  apply uniform_residual_integral_of_profile hT R
    (uniform_aestronglyMeasurable_pieceResidual T T H Hd hH
      (HasDerivWithinAt.continuousOn hd)) L M c₀
  intro s hs _hregular
  have ht : (T : ℝ)*s ∈ Icc (0 : ℝ) T :=
    ⟨mul_nonneg hTr.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hTr.le).trans_eq (mul_one _)⟩
  have hp := unitPhysicalResidual_profile_bound hT H Hd hH hd hbd hl ht hw hwidth
  dsimp only at hp
  have hb := mul_le_mul_of_nonneg_left hp hTr.le
  simp only [unitPhysicalResidual, mul_div_cancel_left₀ _ hTr.ne',
    norm_smul_of_nonneg (by positivity : 0 ≤ (1 / T : ℝ)),
    ← mul_assoc, mul_one_div_cancel hTr.ne', one_mul] at hb
  exact hb.trans_eq (by dsimp only [c₀]; field_simp)
end UnitaryProducts.PaperProof
