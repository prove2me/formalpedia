-- Prove2me | Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:50.209487+00:00
-- url     : https://prove2.me/theorems/c72a3469-7326-5196-b901-4e74e27a104f
-- title:
--   Mem Prod Of Mem Tsupport
-- statement:
--   Definitions and structural lemmas for Mem Prod Of Mem Tsupport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemProdOfMemTsupport.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEllipticCharpolyCompactSectionStatement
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
namespace GlobalTheory.CompanionTheory.FinPol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CompanionTheory.FinPol


