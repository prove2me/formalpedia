-- Prove2me | solution 1 for UpperTheory.GalS.g3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:14.902718+00:00
-- url     : https://prove2.me/submissions/0226996f-b2a1-44b9-b3a9-ed17d1b4c925

import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {N}
namespace UpperTheory.GalS
theorem _root_.solution {i : N.Loc} {r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i))} (h : At.G3 N i r) : G3 N i r := ⟨fun _ => h.1, h.2⟩
end UpperTheory.GalS
