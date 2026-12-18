-- Prove2me | solution 1 for GlobalTheory.GenSpecialDvr.isDiscreteValuationRing_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:16:02.968829+00:00
-- url     : https://prove2.me/submissions/f688700a-2e8b-49f7-b345-41282ae009f8

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_a6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelGenericSpecialDvr
import Theorems.hex_f9.hex_0c.Thm_GlobalTheory_GenSpecialDvr_coheight_eq_one
import Theorems.hex_1f.hex_4a.Thm_GlobalTheory_Discrepancy_DivOver_IsAt_coheight_eq_one
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_ef.hex_3e.Thm_GlobalTheory_PrimeSection_isDiscreteValuationRing_stalk
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
open GlobalTheory GlobalTheory.GenSpecialDvr
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.GenSpecialDvr
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ η : B.X, IsGenSpecial B η → IsDiscreteValuationRing (B.X.presheaf.stalk η) :=
  fun _ _ _ _ B _ η hη =>
    GlobalTheory.IsNormalScheme.isDiscreteValuationRing_stalk (coheight_eq_one B η hη)
end GlobalTheory.GenSpecialDvr
