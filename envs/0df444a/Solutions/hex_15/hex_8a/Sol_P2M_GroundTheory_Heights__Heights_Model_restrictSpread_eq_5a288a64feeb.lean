-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_restrictSpread_eq_5a288a64feeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:56:07.213912+00:00
-- url     : https://prove2.me/submissions/6106f8b8-73ba-49fe-87c9-ab0b0b4c55c4

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
import Theorems.hex_c9.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_rfl_58aa870216ac
import Theorems.hex_0c.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_eq_refl_trans_89064d77c543
import Theorems.hex_24.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackComp_trans_congr_76dd066c1c0a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.Model
theorem _root_.solution {X : Scheme.{0}} (f : X ⟶ SpecZ) (R : Type) [CommRing R]
    (E : (baseChange f R).Modules) {V W : X.Opens} (h : V ≤ W) {E' : (W : Scheme.{0}).Modules}
    (α : (Scheme.Modules.pullback (baseChangeMap f R ∣_ W)).obj E' ≅
      (Scheme.Modules.pullback (baseChangeMap f R ⁻¹ᵁ W).ι).obj E) :
    restrictSpread f R E h α =
      (pullbackCompIso (morphismRestrict_homOfLE (baseChangeMap f R) V W h) (Iso.refl _)).symm ≪≫
        pullbackCompIso rfl α ≪≫
        (pullbackCompIso (Scheme.homOfLE_ι _ ((baseChangeMap f R).preimage_mono h)) (Iso.refl _)).symm := by
  rw [restrictSpread, ← Iso.trans_assoc, pullbackComp_trans_congr, pullbackComp_trans_congr,
    pullbackCompIso_eq_refl_trans _ α, pullbackCompIso_rfl, Iso.trans_assoc]
end GroundTheory.Heights₂.Heights.Model
