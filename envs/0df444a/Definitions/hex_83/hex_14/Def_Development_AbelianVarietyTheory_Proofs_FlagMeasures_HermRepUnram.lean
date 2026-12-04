-- Prove2me | Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermRepUnram
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermRepUnram
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:26:13.198352+00:00
-- url     : https://prove2.me/theorems/831498ab-6684-5588-b181-f4bea009b40a
-- title:
--   Herm Rep Unram
-- statement:
--   Definitions and structural lemmas for Herm Rep Unram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermRepUnram.lean

import Mathlib
import Definitions.hex_3d.hex_68.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLandSt
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BinaryHermitianFormRepresentsTotallyPositiveStatement
import Theorems.hex_7d.hex_cd.Thm_GlobalTheory_T_binaryHermitianForm_represents_totallyPositive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
theorem hermRepUnram : Formalism.HermitianLattices.Ext.L3.HermRepUnram := GlobalTheory.T.binaryHermitianForm_represents_totallyPositive
instance : Fact (Formalism.HermitianLattices.Ext.L3.HermRepUnram) := ⟨hermRepUnram⟩
end GlobalTheory


