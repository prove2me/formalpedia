-- Prove2me | solution 1 for UpperTheory.V.Z.Bc.imagQuadDescent_of_descentQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:46.119603+00:00
-- url     : https://prove2.me/submissions/a8f74658-e040-45f9-b361-21d059c8ea6d

import Definitions.hex_8b.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_DescentQOfCyclicRankTwo
import Definitions.hex_b9.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_ImagQuadraticDescentGL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Bc
namespace UpperTheory.V.Z.Bc
theorem _root_.solution (h : DescQ) : ImagQuadraticDescentGL2 := fun M _ _ h2 hM s i hc hr _ => (h M h2 hM).1 s i hc hr
end UpperTheory.V.Z.Bc
