-- Prove2me | Definitions.hex_3d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolicStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:03:23.060303+00:00
-- url     : https://prove2.me/theorems/3dae80ef-e268-58c9-a2b8-ecaead167e90
-- title:
--   Split Torus In Levi Parabolic Statement
-- statement:
--   Definitions and structural lemmas for Split Torus In Levi Parabolic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusInLeviParabolicStatement.lean

import Mathlib
import Definitions.hex_89.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolic
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct


