-- Prove2me | Definitions.hex_41.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrime
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:39:56.983156+00:00
-- url     : https://prove2.me/theorems/4150f956-e8ff-4eec-a4e7-9e2d99db88b1
-- title:
--   Exists Dual Basis Of Unimodular Lattice At Prime
-- statement:
--   Definitions and structural lemmas for Exists Dual Basis Of Unimodular Lattice At Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDualBasisOfUnimodularLatticeAtPrime.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace GlobalTheory.MomDual
variable {g : ℕ}
end GlobalTheory.MomDual


