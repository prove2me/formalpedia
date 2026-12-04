-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isIso_counit_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:41:23.723458+00:00
-- url     : https://prove2.me/submissions/575df66c-9d67-40ed-a5c0-8f9e3dbca7d9

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Theorems.hex_29.hex_b6.Thm_GroundTheory_Arith_SchemeCoh_bijective_unit_app_of_le
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward
import Theorems.hex_9a.hex_e4.Thm_GroundTheory_Arith_SchemeCoh_isIso_of_bijective_app
import Theorems.hex_89.hex_01.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pushforward_of_isAffineHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (j : Y ⟶ X) [IsClosedImmersion j] (G : Y.Modules)
    [G.IsQuasicoherent] :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction j).counit.app G) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  let P := (Scheme.Modules.pushforward j).obj G
  have : P.IsQuasicoherent := isQuasicoherent_pushforward_of_isAffineHom j G
  have : IsClosedImmersion (j ∣_ ⊤) := inferInstance
  have hu : IsIso (adj.unit.app P) := by
    refine isIso_of_bijective_app _ fun V => ?_
    refine bijective_unit_app_of_le j P ⊤ (fun V _ _ a ha m => ?_) V le_top
    change j.app V a • (show Γ(G, j ⁻¹ᵁ V) from m) = 0
    rw [ha, zero_smul]
  have htri := adj.right_triangle_components G
  have hp : IsIso ((Scheme.Modules.pushforward j).map (adj.counit.app G)) := by
    have : (Scheme.Modules.pushforward j).map (adj.counit.app G) = inv (adj.unit.app P) := by
      rw [← cancel_epi (adj.unit.app P), IsIso.hom_inv_id]
      exact htri
    rw [this]
    infer_instance
  refine isIso_of_bijective_app _ fun V => ?_
  obtain ⟨U, rfl⟩ : ∃ U : X.Opens, j ⁻¹ᵁ U = V := by
    obtain ⟨U, hU, hUV⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.1 V.isOpen
    exact ⟨⟨U, hU⟩, Opens.ext hUV⟩
  exact ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pushforward j).map (adj.counit.app G)).app U)
end GroundTheory.Arith.SchemeCoh
