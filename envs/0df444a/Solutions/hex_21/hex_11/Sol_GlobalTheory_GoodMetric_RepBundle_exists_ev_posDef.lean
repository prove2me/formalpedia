-- Prove2me | solution 1 for GlobalTheory.GoodMetric.RepBundle.exists_ev_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:43:06.944083+00:00
-- url     : https://prove2.me/submissions/f2a3a44f-0810-4a02-806e-adeb0833ac4e

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_42.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepInducedBundleAndMetric
import Theorems.hex_86.hex_2c.Thm_GlobalTheory_GoodMetric_RepBundle_ev_conjTranspose
import Theorems.hex_3f.hex_85.Thm_P2M_GlobalTheory_GoodMetric_RepBundle_exists_eq_conjTranspose_mul_self__1a8507191251
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_da.hex_c6.Thm_GlobalTheory_CubicUnit_ev_mul
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CxPts_ev_mul
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_da.hex_59.Thm_GlobalTheory_FormPoly_ev_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_4f.hex_e8.Thm_GlobalTheory_PolyNorm_ev_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Matrix ComplexOrder Topology ContDiff
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.RepBundle
variable {ι : Type} {m : ι → ℕ}
variable (ρ : PolyRep m)
variable {K : Type} [Field K] {A : Mat m K}
namespace GlobalTheory.GoodMetric.RepBundle
theorem _root_.solution {H : Mat m ℂ} (hH : ∀ τ, (H τ).PosDef) :
    ∃ P : Matrix (Fin ρ.M) (Fin ρ.M) ℂ, P.det ≠ 0 ∧ ρ.ev H = Pᴴ * P := by
  choose B hB using fun τ => exists_eq_conjTranspose_mul_self' (hH τ).posSemidef
  have hd (τ : ι) : (B τ).det ≠ 0 := fun h => by
    have := (hH τ).det_pos
    rw [hB τ, Matrix.det_mul, h, mul_zero] at this
    exact lt_irrefl _ this
  have e : H = (fun τ => (B τ)ᴴ) * B := funext hB
  refine ⟨ρ.ev B, det_ev_ne ρ hd, ?_⟩
  rw [e, ev_mul, ev_conjTranspose]
end GlobalTheory.GoodMetric.RepBundle
