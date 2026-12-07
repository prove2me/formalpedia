-- Prove2me | solution 1 for UpperTheory.GalC.Tr.ptV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:36:52.673574+00:00
-- url     : https://prove2.me/submissions/a9eb64a1-4d56-4197-b665-1daff20c2b21

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.NRows
variable {D : D7} {c : CutD D}
namespace UpperTheory.GalC.Tr
theorem _root_.solution (i : (cut D c).nd.Loc) (P : D.naut.AV i.1) (x : (cut D c).nd.X i) :
    (cut D c).naut.ptV i P = some x ↔ D.naut.ptV i.1 P = some x.1 := optIn_eq_some
end UpperTheory.GalC.Tr
