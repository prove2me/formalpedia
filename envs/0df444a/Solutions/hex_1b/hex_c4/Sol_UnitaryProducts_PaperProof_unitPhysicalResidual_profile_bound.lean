-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitPhysicalResidual_profile_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:22.110734+00:00
-- url     : https://prove2.me/submissions/90892e5f-4f69-491f-aa67-f9f48c1e1a81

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
public import Theorems.hex_06.hex_96.Thm_UnitaryProducts_PaperProof_uniform_corrector_norm_LM
public import Theorems.hex_d8.hex_cc.Thm_UnitaryProducts_PaperProof_uniform_local_bounds
public import Theorems.hex_86.hex_bc.Thm_UnitaryProducts_PaperProof_unitPhysicalResidual_integral_product_bound
public import Theorems.hex_20.hex_e3.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_bounds
public import Theorems.hex_5d.hex_15.Thm_UnitaryProducts_Paper_UnitStepsProse_local_taylor_chain
public import Theorems.hex_a5.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_sample_mem
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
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
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T T H hH w) :
    let τ := t - clock t
    let c₀ := frameBound w-frameBound (w/2)/2
    ‖unitPhysicalResidual T H Hd hH t‖ ≤
      (1 / (T : ℝ)^2) * (M*τ^2/2+|τ| * (c₀+τ^2/2)*L^2) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hs : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩
  have hq := sample_mem (N := T) hs
  simp only [sample, mul_div_cancel₀ _ hTr.ne'] at hq
  have hlocal := local_taylor_chain hTr.le hTr hd hl hq
    (show ((clock t : ℝ) + (t - clock t)) / T ∈ Icc (0 : ℝ) 1 by
      convert hs using 1; congr 1; ring)
  have hshift := intervalIntegral.integral_comp_add_right
    (fun σ ↦ (1 / T : ℝ) • Hd (σ / T) - (1 / T : ℝ) • Hd ((clock t : ℝ) / T))
    (clock t : ℝ) (a := 0) (b := t - clock t)
  simp only [zero_add, sub_add_cancel] at hshift
  have hscale : (T : ℝ) / (T : ℝ)^2 = 1 / T := by field_simp
  have hi : ‖∫ σ in (clock t : ℝ)..t, (1 / T : ℝ) • Hd (σ / T) -
      (1 / T : ℝ) • Hd ((clock t : ℝ) / T)‖ ≤
      M / (T : ℝ)^2 * ((t - clock t)^2 / 2) := by
    rw [← hshift]
    have hb := hlocal.1.symm.trans_le (hlocal.2.1.trans_eq hlocal.2.2)
    simp only [hscale, add_comm (clock t : ℝ)] at hb
    exact hb.trans_eq (by field_simp)
  have hK : ‖H (t / T) - H ((clock t : ℝ) / T)‖ ≤ L / T * |t - clock t| := by
    have hb := (uniform_local_bounds (N := T) hTr.le H Hd hd hbd hl hq hs).1
    rw [← sub_div, abs_div, abs_of_pos hTr] at hb
    exact hb.trans_eq (by ring)
  have hclock := clock_bounds (N := T) hs
  simp only [mul_div_cancel₀ _ hTr.ne'] at hclock
  have hy := uniform_corrector_norm_LM hTr.le T H Hd hH hw hwidth
    hclock (hbd _ hq) (t := t - clock t)
  simp only [hscale] at hy
  have hL : 0 ≤ L := (norm_nonneg _).trans (hbd _ hs)
  have hsplit := unitPhysicalResidual_integral_product_bound hT H Hd hH hd
    (continuousOn_of_norm_sub_le hl) ht
  apply hsplit.trans
  have hprod := mul_le_mul hK hy (norm_nonneg _) (by positivity : 0 ≤ L / T * |t - clock t|)
  exact (add_le_add hi hprod).trans_eq (by field_simp)
end UnitaryProducts.PaperProof
