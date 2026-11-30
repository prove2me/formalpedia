-- Prove2me | Definitions.hex_43.hex_c1.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeOfCoefficientJump
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeOfCoefficientJump
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:02:41.464684+00:00
-- url     : https://prove2.me/theorems/43c108eb-d891-53bd-a084-3e810fbb489e
-- title:
--   Base Change Of Coefficient Jump
-- statement:
--   Definitions and structural lemmas for Base Change Of Coefficient Jump, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangeOfCoefficientJump.lean

import Definitions.hex_7f.hex_2e.Def_Formalism_SharpRestriction_LevelLetterCocycles_BcAtDesc
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
namespace Formalism.MainNotions.UnusedSlot80.BCF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.UnusedSlot80.BCW
variable {l : ℕ} [Fact l.Prime]
end Formalism.MainNotions.UnusedSlot80.BCF


