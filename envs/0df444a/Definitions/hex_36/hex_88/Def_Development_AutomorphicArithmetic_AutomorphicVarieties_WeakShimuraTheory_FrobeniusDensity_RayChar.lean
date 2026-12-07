-- Prove2me | Definitions.hex_36.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_RayChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_RayChar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:49:56.671047+00:00
-- url     : https://prove2.me/theorems/36887431-11b6-5f9c-a88a-c393988bda09
-- title:
--   Ray Char
-- statement:
--   Definitions and structural lemmas for Ray Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusDensity/RayChar.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_9c.hex_87.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_ArtinA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.Tw
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {C : Type} [CommGroup C]
noncomputable def rcExt (f : Ideal (𝓞 K) → C) (I : FractionalIdeal (𝓞 K)⁰ K) : C :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), f v.asIdeal ^ FractionalIdeal.count K v I
end UpperTheory.V.Ws.Tw


