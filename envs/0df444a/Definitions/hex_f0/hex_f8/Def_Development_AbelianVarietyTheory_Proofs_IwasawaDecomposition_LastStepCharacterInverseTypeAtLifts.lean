-- Prove2me | Definitions.hex_f0.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepCharacterInverseTypeAtLifts
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepCharacterInverseTypeAtLifts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T06:12:13.102864+00:00
-- url     : https://prove2.me/theorems/f0f8c4c7-c324-5d43-960e-1f87e19bbf22
-- title:
--   Last Step Character Inverse Type At Lifts
-- statement:
--   Definitions and structural lemmas for Last Step Character Inverse Type At Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepCharacterInverseTypeAtLifts.lean

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_af.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimeRowTypeTopRestrictionMulLevelCharEqOneStatement
import Definitions.hex_d3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimeRowTypeTopRestrictionMulLevelCharEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.AdT
end GlobalTheory.Mem.Col2.AdT


