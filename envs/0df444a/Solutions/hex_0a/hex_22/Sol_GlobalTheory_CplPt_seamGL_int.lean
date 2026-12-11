-- Prove2me | solution 1 for GlobalTheory.CplPt.seamGL_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:55:58.517198+00:00
-- url     : https://prove2.me/submissions/56577ced-057f-4d22-96fa-892d71e006c3

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Theorems.hex_bf.hex_44.Thm_GlobalTheory_CplPt_intAt_map
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory.TopStep Formalism.L2.Forms Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.CplPt
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CplPt
theorem _root_.solution {D : D7} {X : Fields} (s : Seam D X) {n : ℕ} {P : HeightOneSpectrum (𝓞 X.E)} (k : GLint X.E n P) (a b : Fin n) :
    IntAt (seamP s P) (((seamGL s k.1 : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) a b) ∧
      IntAt (seamP s P) ((((seamGL s k.1)⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) a b) := by
  have e1 : ∀ g : Sp X.E n ≃ₗ[X.E] Sp X.E n, ((seamGL s g : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) a b =
      s.iE (g (Pi.single b 1) a) := fun g => by
    show ((LinearMap.toMatrix' g.toLinearMap).map (s.iE : X.E →+* D.host.E)) a b = _
    rw [Matrix.map_apply, LinearMap.toMatrix'_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact intAt_map s (glint_entry k a b)
  · rw [← map_inv, e1]
    exact intAt_map s (glint_entry k⁻¹ a b)
end GlobalTheory.CplPt
