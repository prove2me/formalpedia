-- Prove2me | Definitions.hex_49.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralRestrictedProductEqProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralRestrictedProductEqProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:12:09.043951+00:00
-- url     : https://prove2.me/theorems/49c3feda-b12a-51db-9d76-caf6caf3a813
-- title:
--   Orbital Integral Restricted Product Eq Prod
-- statement:
--   Definitions and structural lemmas for Orbital Integral Restricted Product Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralRestrictedProductEqProd.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_b1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartCentralizerIffLocalStatement
import Definitions.hex_de.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexInfConjEqFinprodRestrictedProductStatement
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicatorStatement
import Definitions.hex_23.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupAverageComponentwiseSubgroupEqProdStatement
import Definitions.hex_4c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinprodLocalSumsStatement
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
noncomputable section
namespace GlobalTheory.RestrProd
end GlobalTheory.RestrProd


