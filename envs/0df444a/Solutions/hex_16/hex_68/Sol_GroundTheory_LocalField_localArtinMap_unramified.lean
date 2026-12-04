-- Prove2me | solution 1 for GroundTheory.LocalField.localArtinMap_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:36:58.636466+00:00
-- url     : https://prove2.me/submissions/6202c590-16fc-43ed-be54-822eb3f02271

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_79.hex_20.Def_GroundTheory_LocalFields_LocalArtinCompletion
import Definitions.hex_63.hex_ce.Def_GroundTheory_LocalFields_LocalArtinFunctoriality
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois
import Theorems.hex_5d.hex_b4.Thm_GroundTheory_LocalField_restrictAb_localArtinMap_of_le_maximalUnramifiedExtension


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
open ValuativeRel
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (L : IntermediateField K Ω) (hL : IsUnramifiedSubextension L)
    (x : Kˣ) :
    have := hL.1
    have := hL.isGalois
    restrictAb L (hL.le_maximalUnramifiedExtension.trans maximalUnramifiedExtension_le_maximalAbelianExtension)
      (localArtinMap K Ω x) = unramifiedFrobenius K Ω L ^ ord (x : K) :=
  have := hL.1
  have := hL.isGalois
  restrictAb_localArtinMap_of_le_maximalUnramifiedExtension L hL.le_maximalUnramifiedExtension x
end GroundTheory.LocalField
