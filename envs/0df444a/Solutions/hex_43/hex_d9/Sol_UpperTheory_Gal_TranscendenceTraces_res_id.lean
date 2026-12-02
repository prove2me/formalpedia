-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.res_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:25:50.022634+00:00
-- url     : https://prove2.me/submissions/086fd7c8-ea20-401c-ad4d-9af8d3a48598

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_WtDegConst
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
variable {R : Type} [CommRing R] {F G : Shv R}
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution {U : Scheme.{0}} (x : Sec F U) : Sec.res (𝟙 U) x = x := congrArg (fun h => h.hom x) (F.obj.map_id (op U))
end UpperTheory.Gal.TranscendenceTraces
