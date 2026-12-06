-- Prove2me | Definitions.hex_da.hex_bb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MuCharHoldsTyz
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MuCharHoldsTyz
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:08:27.297845+00:00
-- url     : https://prove2.me/theorems/dabb339d-4dc4-5d0c-bf76-a56e49899d5e
-- title:
--   Mu Char Holds Tyz
-- statement:
--   Definitions and structural lemmas for Mu Char Holds Tyz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/MuCharHoldsTyz.lean

import Definitions.hex_3e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacter
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_04.hex_37.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeCharEqOfLAdicRealisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
namespace GlobalTheory.MuCharProof
abbrev _root_.GlobalTheory.MuCharProof.muChar_holds_tyz : Prop :=  _root_.GlobalTheory.StringRepresentationDecomposition.MuCharacterCondition
end GlobalTheory.MuCharProof
end
end


