-- Prove2me | solution 1 for GroundTheory.LocalField.localArtinMap_uniformizer_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:24:56.548359+00:00
-- url     : https://prove2.me/submissions/0c6f4ec0-4022-4d25-a19d-ad85f4fa75cd

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Theorems.hex_63.hex_6e.Thm_GroundTheory_LocalField_restrictAb_localArtinMap_uniformizer
import Theorems.hex_1d.hex_04.Thm_GroundTheory_LocalField_restrictAb_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution {π : Kˣ} (hπ : ord (π : K) = 1) {y : Ω}
    (hy : y ∈ maximalUnramifiedExtension K Ω) :
    ((localArtinMap K Ω π ⟨y, maximalUnramifiedExtension_le_maximalAbelianExtension hy⟩ :
      maximalAbelianExtension K Ω) : Ω) =
      (maximalUnramifiedExtensionFrobenius K Ω ⟨y, hy⟩ : Ω) := by
  rw [← restrictAb_localArtinMap_uniformizer hπ, restrictAb_apply]
end GroundTheory.LocalField
