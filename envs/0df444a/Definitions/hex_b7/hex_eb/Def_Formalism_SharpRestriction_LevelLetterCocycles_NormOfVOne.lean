-- Prove2me | Definitions.hex_b7.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:05.123229+00:00
-- url     : https://prove2.me/theorems/b7eba27d-2625-5685-8f24-5f34cf965ad7
-- title:
--   Norm Of VOne
-- statement:
--   Definitions and structural lemmas for Norm Of VOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormOfVOne.lean

import Mathlib
import Definitions.hex_fd.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_T2SpaceLatticeVOfGoodSituation
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]
end Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators


