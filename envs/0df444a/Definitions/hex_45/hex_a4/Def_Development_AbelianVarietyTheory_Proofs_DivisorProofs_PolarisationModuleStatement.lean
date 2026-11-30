-- Prove2me | Definitions.hex_45.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationModuleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationModuleStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T18:39:37.082119+00:00
-- url     : https://prove2.me/theorems/45a4d247-f8de-4309-8e68-4c2fe99a9d2e
-- title:
--   Polarisation Module Statement
-- statement:
--   Definitions and structural lemmas for Polarisation Module Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisationModuleStatement.lean

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_87.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLatticeStatement
import Definitions.hex_1d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndexStatement
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationModuleUnitDualStatement
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImaginaryGeneratorCmTypeStatement
import Definitions.hex_45.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCoprimeOfTorsionStatement
import Definitions.hex_8d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationLatticeFgStatement
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscriminantMulTraceDualIntegralStatement
import Definitions.hex_f0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeIntegerInIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex
namespace GlobalTheory.PolarisationModuleProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.PolarisationModuleProof


