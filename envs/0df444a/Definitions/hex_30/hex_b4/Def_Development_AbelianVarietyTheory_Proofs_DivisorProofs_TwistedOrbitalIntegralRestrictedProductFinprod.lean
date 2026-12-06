-- Prove2me | Definitions.hex_30.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralRestrictedProductFinprod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralRestrictedProductFinprod
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:04:52.294637+00:00
-- url     : https://prove2.me/theorems/30b43870-8199-5446-be2f-95ca807783a4
-- title:
--   Twisted Orbital Integral Restricted Product Finprod
-- statement:
--   Definitions and structural lemmas for Twisted Orbital Integral Restricted Product Finprod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralRestrictedProductFinprod.lean

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
import Definitions.hex_05.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetRestrictedProductEqProdStatement
import Definitions.hex_9e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerRestrictedProductIffStatement
import Definitions.hex_c6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalTermEqFinprodLocalTermsStatement
import Definitions.hex_b2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralPointTermDoubleCosetInvariStatement
import Definitions.hex_0a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwistedOrbitalPointTermNeZeroStatement
import Definitions.hex_71.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralPointTermOneUnramifiedStatement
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
namespace GlobalTheory.EulerAbs
end GlobalTheory.EulerAbs


