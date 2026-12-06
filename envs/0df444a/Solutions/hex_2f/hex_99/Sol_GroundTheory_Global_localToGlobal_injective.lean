-- Prove2me | solution 1 for GroundTheory.Global.localToGlobal_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:29:31.74657+00:00
-- url     : https://prove2.me/submissions/c00afe83-8f87-42b0-a274-49859b7330e9

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
  (u : HeightOneSpectrum (𝓞 (fixedField H))) (w : HeightOneSpectrum (𝓞 L))
variable [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
attribute [local instance] isScalarTower_adicCompletion
omit [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal]
namespace GroundTheory.Global
theorem _root_.solution : Function.Injective (localToGlobal v w) :=
  fun _ _ h ↦ (decompositionMulEquiv v w).symm.injective (Subtype.ext h)
end GroundTheory.Global
