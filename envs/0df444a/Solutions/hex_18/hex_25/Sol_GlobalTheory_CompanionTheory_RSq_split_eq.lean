-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSq.split_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:30:31.832859+00:00
-- url     : https://prove2.me/submissions/9e771590-d0b1-45f5-b91f-2d3d86af374c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
import Theorems.hex_08.hex_08.Thm_GlobalTheory_CompanionTheory_RSq_prod_fst_one
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_GL2Classical_diagonal_mul_realEmb_mul_finEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift toReal)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical
namespace GlobalTheory.CompanionTheory.RSq
theorem _root_.solution (h : G2) (hinf : ∀ w, infAt w h = 1) (γ : GL (Fin 2) ℚ) (x : GL (Fin 2) ℝ) :
    realEmb x * h = dia2 γ * (realEmb ((toReal γ)⁻¹ * x) *
      finEmb ℚ 2 ((finiteDiagonal ℚ 2 γ)⁻¹ * (prodEquiv ℚ 2 h).2)) := by
  have h1 : h = finEmb ℚ 2 (prodEquiv ℚ 2 h).2 := by
    apply (prodEquiv ℚ 2).injective
    rw [prodEquiv_finEmb]
    exact Prod.ext (prod_fst_one h hinf) rfl
  have := diagonal_mul_realEmb_mul_finEmb 1 γ x (prodEquiv ℚ 2 h).2
  rw [map_one, one_mul, one_mul, ← h1] at this
  rw [this, mul_assoc]
end GlobalTheory.CompanionTheory.RSq
