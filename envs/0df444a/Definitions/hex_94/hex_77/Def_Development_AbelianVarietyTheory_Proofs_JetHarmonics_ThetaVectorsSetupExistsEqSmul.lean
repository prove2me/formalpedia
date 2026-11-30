-- Prove2me | Definitions.hex_94.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaVectorsSetupExistsEqSmul
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaVectorsSetupExistsEqSmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:40:10.211936+00:00
-- url     : https://prove2.me/theorems/947782b1-052f-4f49-bc9b-fd8a8a47ba5d
-- title:
--   Theta Vectors Setup Exists Eq Smul
-- statement:
--   Definitions and structural lemmas for Theta Vectors Setup Exists Eq Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaVectorsSetupExistsEqSmul.lean

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsImEqLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open Matrix
namespace GlobalTheory.MomOne.ThetaLine
variable {g : ℕ}
end GlobalTheory.MomOne.ThetaLine


