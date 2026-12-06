-- Prove2me | solution 2 for GlobalTheory.ThetaTransport.eq_zero_of_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:04.893821+00:00
-- url     : https://prove2.me/submissions/932e72d2-e124-463b-9bb6-c7909a3640f1

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
namespace GlobalTheory.ThetaTransport
theorem _root_.solution {G F : Type} [CommGroup G] [CommRing F] [IsDomain F] {n : ℕ} (δ : Fin n → G → Fˣ)
    (hδ : ∀ i a, ∃ u, ∀ b, δ i (a * b) = u * δ i b)
    (hsep : ∀ i j, (∀ a, δ i a * (δ i 1)⁻¹ = δ j a * (δ j 1)⁻¹) → i = j) (w : Fin n → F)
    (hw : ∀ a, ∑ i, (δ i a).val * w i = 0) (i : Fin n) : w i = 0 := by
  let χ : Fin n → G →* F := fun i => (Units.coeHom F).comp (MonoidHom.mk' (fun a => δ i a * (δ i 1)⁻¹) fun a b => by
    obtain ⟨u, hu⟩ := hδ i a
    have := hu 1
    rw [_root_.mul_one] at this
    rw [hu, this, mul_inv_cancel_right, _root_.mul_assoc])
  have hχ : Function.Injective χ := fun i j h => hsep i j fun a => Units.ext (DFunLike.congr_fun h a)
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom G F).comp χ hχ)
    (fun i => (δ i 1).val * w i) (funext fun a => by
      rw [Finset.sum_apply, Pi.zero_apply, ← hw a]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (δ i 1).val * w i * (δ i a * (δ i 1)⁻¹).val = _
      rw [mul_right_comm, ← Units.val_mul, mul_comm (δ i a), mul_inv_cancel_left]) i
  exact (Units.mul_right_eq_zero _).1 this
end GlobalTheory.ThetaTransport
