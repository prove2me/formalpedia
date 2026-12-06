-- Prove2me | Definitions.hex_ce.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralUnitIndicatorEventuallyOneClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralUnitIndicatorEventuallyOneClass
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:48:49.045837+00:00
-- url     : https://prove2.me/theorems/ce0dbc6e-b7cd-5eeb-88c9-45ab15e61183
-- title:
--   Orbital Integral Unit Indicator Eventually One Class
-- statement:
--   Definitions and structural lemmas for Orbital Integral Unit Indicator Eventually One Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralUnitIndicatorEventuallyOneClass.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_7d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreservingStatement
import Definitions.hex_d6.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralLiftCoprimeDerivativeStatement
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjSetLocalUnitaryEqDoubleCosetStatement
import Definitions.hex_06.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerLeConjIntegralUnitaryStatement
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignFullCharpolyEqOneStatement
import Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignKernelCharFactorConjInvariantStatement
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalSignEqOneOfIntegralSeparableReductioStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCT.OrbUnit
open DoubleCoset
end GlobalTheory.BCT.OrbUnit
namespace GlobalTheory.BCT.OrbUnit
end GlobalTheory.BCT.OrbUnit


