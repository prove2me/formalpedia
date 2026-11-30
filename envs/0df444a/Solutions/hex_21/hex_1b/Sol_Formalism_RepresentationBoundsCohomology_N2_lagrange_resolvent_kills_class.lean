-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.lagrange_resolvent_kills_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:53:31.363798+00:00
-- url     : https://prove2.me/submissions/33702040-5497-481d-9da7-b3643f9374d6

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Theorems.hex_42.hex_2c.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_annihilation
import Theorems.hex_36.hex_98.Thm_Formalism_WindowSums_lagrange_annihilation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatLagrangeKill := by
  intro ℓ _ O _ _ S₁ S₂ c sg P _ _ g hdisj hassoc h1 h2 x
  obtain ⟨p₁, p₂, hp⟩ := Ideal.mem_span_pair.1 (lagrange_annihilation ℓ O S₁ S₂ c sg hdisj hassoc)
  have h3 : aeval g (C ((ℓ : O) ^ lagE ℓ sg S₁ S₂)) = 0 := by
    rw [← hp, map_add, map_mul, map_mul, h1, h2, mul_zero, mul_zero, add_zero]
  rw [aeval_C, Algebra.algebraMap_eq_smul_one] at h3
  have h4 : (((ℓ : O) ^ lagE ℓ sg S₁ S₂) • (1 : Module.End O P)) x = (0 : Module.End O P) x := by
    rw [h3]
  exact h4
end Formalism.RepresentationBoundsCohomology.N2
