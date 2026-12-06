-- Prove2me | solution 1 for P2M_UpperTheory_GalS_strN__d375815d5baa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:40.525046+00:00
-- url     : https://prove2.me/submissions/0dfd1cb4-cab0-4a12-b4f7-dbe9ce1090f3

import Definitions.hex_4b.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_HeckeCharacterEqualityOfRealisation
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition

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
open UpperTheory.GalN (RelA)
namespace UpperTheory.GalS
theorem _root_.solution {D : D7} {i : D.nd.Loc} {p : Part D.naut.CG} {R : G D.host.E D.nd.Om →* GL (Fin p.a) (Qbar (D.nd.l i))}
    (h : IsStringRepN D i p R) : IsStringRepN D i p R := h
end UpperTheory.GalS
