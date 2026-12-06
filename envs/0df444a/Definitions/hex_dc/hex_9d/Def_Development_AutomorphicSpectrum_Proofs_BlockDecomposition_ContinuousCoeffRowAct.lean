-- Prove2me | Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:13.228476+00:00
-- url     : https://prove2.me/theorems/dc9de379-fb4c-559d-ad01-37f6bde2264a
-- title:
--   Continuous Coeff Row Act
-- statement:
--   Definitions and structural lemmas for Continuous Coeff Row Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoeffRowAct.lean

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.CompanionTheory.WInfCont
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.CompanionTheory.WInfCont


