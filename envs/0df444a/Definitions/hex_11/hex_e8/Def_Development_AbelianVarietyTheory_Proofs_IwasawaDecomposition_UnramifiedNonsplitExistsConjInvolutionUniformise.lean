-- Prove2me | Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedNonsplitExistsConjInvolutionUniformise
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedNonsplitExistsConjInvolutionUniformise
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:26:34.858826+00:00
-- url     : https://prove2.me/theorems/11e8703c-a917-5e92-b6e4-ce8d57534bff
-- title:
--   Unramified Nonsplit Exists Conj Involution Uniformise
-- statement:
--   Definitions and structural lemmas for Unramified Nonsplit Exists Conj Involution Uniformise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnramifiedNonsplitExistsConjInvolutionUniformise.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_ad.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplexConjIsometryInertCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
namespace GlobalTheory.InertPlaceConj
open GlobalTheory.SelfDualGenus
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.InertPlaceConj


