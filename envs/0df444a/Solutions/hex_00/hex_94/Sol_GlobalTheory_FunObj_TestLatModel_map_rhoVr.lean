-- Prove2me | solution 1 for GlobalTheory.FunObj.TestLatModel.map_rhoVr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:39.18679+00:00
-- url     : https://prove2.me/submissions/141c4a2f-0b26-48ee-9985-4978cf574e34

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_3c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClPlusAndExistsCoords
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1a.hex_a4.Thm_Formalism_L2_DIV_bc_coe
import Theorems.hex_9e.hex_ed.Thm_Formalism_L2_DIV_embGL_coe
import Theorems.hex_53.hex_6e.Thm_Formalism_L2_DIV_embGL_inv
import Theorems.hex_1d.hex_16.Thm_Formalism_L2_DIV_invTrK_coe
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3c.hex_ee.Thm_Formalism_UG_P_bc_coe
import Theorems.hex_37.hex_10.Thm_GlobalTheory_CoefModel_mapVV_rhoK
import Theorems.hex_c6.hex_6b.Thm_GlobalTheory_CoefModel_realGL_rat
import Theorems.hex_12.hex_2c.Thm_GlobalTheory_ThetaFiresProbe_labE_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG Formalism.IndefR
open GlobalTheory.ChiGrid GlobalTheory.TestLat GlobalTheory.CoefModel
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.TestLatModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GlobalTheory.ChiGrid.GridData L sc}
namespace GlobalTheory.FunObj.TestLatModel
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (lam : D.what₂.Tau → DomWeight V.rank) (γ : GQ V)
    (γE : GL (Fin V.rank) D.host.E) (h : Bridge.IsRatMat V γ γE) (x : GA D V) (v : VV D.what₂.LL lam) :
    rhoK lam (invTrK (realGL θ V (γ.1 * x)⁻¹)) (mapVV D.what₂.embLL lam (rhoVr (labLL D) lam γE v)) =
      rhoK lam (invTrK (realGL θ V x⁻¹)) (mapVV D.what₂.embLL lam v) := by
  have hlab : ∀ τ x, D.what₂.embLL (labLL D τ x) = tauE D τ x := fun τ x =>
    DFunLike.congr_fun (GlobalTheory.ThetaFiresProbe.labE_fixed τ) x
  have e : (fun τ => Formalism.UG.bc D.what₂.embLL (invTrK (embGL (labLL D) γE) τ)) = invTrK (realGL θ V γ) := by
    funext τ
    apply Units.ext
    rw [bc_coe, invTrK_coe, invTrK_coe, realGL_rat hθ V γ γE h, embGL_inv, ← map_inv, embGL_coe, bc_coe]
    ext a b
    exact hlab _ _
  have e2 : (γ.1 * x)⁻¹ * γ.1 = x⁻¹ := by group
  show rhoK _ _ (mapVV _ _ (rhoK lam (invTrK (embGL (labLL D) γE)) _)) = _
  rw [mapVV_rhoK, e, ← Module.End.mul_apply, ← map_mul (rhoK lam), ← map_mul invTrK, ← map_mul (realGL θ V), e2]
end GlobalTheory.FunObj.TestLatModel
