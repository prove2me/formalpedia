-- Prove2me | solution 1 for GlobalTheory.ChernReg.JetSmooth.contDiffOn_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:32:20.026591+00:00
-- url     : https://prove2.me/submissions/7d86fa25-594e-45c8-bf49-2acb5b9c4280

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetContDiffOnAndHomogeneous
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.JetSmooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
theorem _root_.solution {A : E → Matrix (Fin d) (Fin d) ℂ} {S : Set E}
    (hA : ∀ k l, ContDiffOn ℝ ∞ (fun z => A z k l) S) (hdet : ∀ z ∈ S, IsUnit (A z).det) (k l : Fin d) :
    ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ k l) S := by
  have hdet' : ∀ (B : E → Matrix (Fin d) (Fin d) ℂ), (∀ k l, ContDiffOn ℝ ∞ (fun z => B z k l) S) →
      ContDiffOn ℝ ∞ (fun z => (B z).det) S := by
    intro B hB
    simp only [Matrix.det_apply]
    apply ContDiffOn.sum; intro σ _
    simp only [Units.smul_def, zsmul_eq_mul]
    exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hB _ _)
  have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate k l) S := by
    simp only [Matrix.adjugate_apply]
    apply hdet'
    intro i j
    simp only [Matrix.updateRow_apply]
    by_cases h : i = l
    · simp only [h, if_true]; exact contDiffOn_const
    · simp only [h, if_false]; exact hA i j
  have hinv : ContDiffOn ℝ ∞ (fun z => ((A z).det)⁻¹) S :=
    (hdet' A hA).inv (fun z hz => (hdet z hz).ne_zero)
  refine (hinv.mul hadj).congr fun z hz => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
