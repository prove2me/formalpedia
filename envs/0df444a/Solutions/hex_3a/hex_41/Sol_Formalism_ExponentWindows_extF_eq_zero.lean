-- Prove2me | solution 1 for Formalism.ExponentWindows.extF_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:22:33.007214+00:00
-- url     : https://prove2.me/submissions/387a42f8-6b0d-48b0-bf36-09dfecc999d5

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_22.hex_5f.Thm_Formalism_ExponentWindows_extF_cst
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {r : ℕ} (φ : (Fin r → O) →ₗ[O] O) {V : Submodule O (Fin r → O)}
    (hφ : ∀ v ∈ V, φ v = 0) {c : Fin r → PowerSeries O} (hc : c ∈ ext V) : extF φ c = 0 := by
  have : ext V ≤ LinearMap.ker (extF φ) := Submodule.span_le.mpr (by
    rintro _ ⟨v, hv, rfl⟩
    simp [extF_cst, hφ v hv])
  exact this hc
end Formalism.ExponentWindows
