-- Prove2me | solution 1 for UnitaryProducts.frameOp_eq_eigenbasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:07.005071+00:00
-- url     : https://prove2.me/submissions/f451b1ec-0e54-4be1-90df-55c4ccd7eb21

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Theorems.hex_25.hex_bb.Thm_UnitaryProducts_Corrector_positiveFrameSeries_ofReal
public import Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult
public import Theorems.hex_b0.hex_9a.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_eigenbasis_entry
public import Theorems.hex_a2.hex_d8.Thm_UnitaryProducts_Corrector_summable_norm_positiveFrameSeries
public import Theorems.hex_f4.hex_1a.Thm_UnitaryProducts_norm_adL_apply_le
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
public import Theorems.hex_bc.hex_06.Thm_UnitaryProducts_tsum_apply_of_summable


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts
open UnitaryProducts.Corrector Complex Matrix Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {h : 𝕄} (hh : h.IsHermitian) {m w : ℝ}
    (hw : w < 2 * π) (hev : ∀ i, hh.eigenvalues i ∈ Icc m (m + w)) (D : 𝕄) :
    frameOp h D
      = (hh.eigenvectorUnitary : 𝕄)
          * Matrix.of (fun a b ↦ (frameMult (hh.eigenvalues a - hh.eigenvalues b) : ℂ)
              * (star (hh.eigenvectorUnitary : 𝕄) * D * hh.eigenvectorUnitary) a b)
          * star (hh.eigenvectorUnitary : 𝕄) := by
  ext a b : 2
  letI : NeZero d := ⟨a.pos.ne'⟩
  apply congrArg (fun X : 𝕄 ↦ X a b)
  let U : 𝕄 := hh.eigenvectorUnitary
  -- the width hypothesis in the operator form used by the series
  -- An eigenvalue (or spectral angle) lies between a and a+w, so w ≥ 0.
  have hw0 : 0 ≤ w := by linarith [(hev 0).1, (hev 0).2]
  have hwidth : ‖h - (((m + w / 2 : ℝ)) : ℂ) • 1‖ ≤ w / 2 :=
    norm_sub_smul_one_le_of_eigenvalues hh hw0 hev
  have had : ‖adL h‖ < 2 * π := by
    apply lt_of_le_of_lt _ hw
    apply ContinuousLinearMap.opNorm_le_bound _ hw0
    intro E
    exact (norm_adL_apply_le h E ((m + w / 2 : ℝ) : ℂ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg E))
  have hsum : Summable (fun n : ℕ ↦ (frameCoeff n : ℂ) • (adL h) ^ n) :=
    (summable_norm_positiveFrameSeries (adL h) had).of_norm
  set D' : 𝕄 := star U * D * U with hD'
  set x : Fin d → Fin d → ℂ :=
    fun a b ↦ ((hh.eigenvalues a - hh.eigenvalues b : ℝ) : ℂ) with hx
  have hfin (M : 𝕄) : U * (star U * M * U) * star U = M :=
    (Unitary.conjStarAlgAut ℂ 𝕄 hh.eigenvectorUnitary).apply_symm_apply M
  have hkey : star U * frameOp h D * U
      = Matrix.of (fun a b ↦ positiveFrameSeries (x a b) * D' a b) := by
    ext a b
    have hsumD := (ContinuousLinearMap.apply ℂ 𝕄 D).summable hsum
    have e := ((entryCLM a b).comp (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star U) U)).map_tsum hsumD
    simp only [ContinuousLinearMap.comp_apply,
      show ∀ M : 𝕄, entryCLM a b M = M a b from fun _ ↦ rfl,
      ContinuousLinearMap.mulLeftRight_apply,
      ContinuousLinearMap.apply_apply] at e
    rw [Matrix.of_apply, frameOp, positiveFrameSeries, positiveFrameSeries,
      tsum_apply_of_summable hsum, e, ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [ContinuousLinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Paper.UnitStepsProse.ad_power_eigenbasis_entry]
    simp only [hx, hD', smul_eq_mul]
    ring
  rw [← hfin (frameOp h D), hkey]
  congr 2
  ext a b
  have hab : |hh.eigenvalues a - hh.eigenvalues b| < 2 * π :=
    abs_lt.mpr ⟨by linarith [(hev a).1, (hev b).2], by linarith [(hev a).2, (hev b).1]⟩
  simp only [Matrix.of_apply, hx, positiveFrameSeries_ofReal, frameBound_abs_eq_frameMult hab]
end UnitaryProducts
