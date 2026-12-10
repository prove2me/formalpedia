-- Prove2me | Definitions.hex_47.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:22:35.892125+00:00
-- url     : https://prove2.me/theorems/470bd3a5-bd88-5a8c-8321-b3416e1e0836
-- title:
--   Self Dual PHolds
-- statement:
--   Definitions and structural lemmas for Self Dual PHolds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/SelfDualPHolds.lean

import Definitions.hex_a5.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrStmt
import Definitions.hex_d6.hex_45.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FiniteAdeleRingNontrivial
import Definitions.hex_7b.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_EqGlobOfHat
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
end Formalism.L2.GlobalTheoryTheory.Br


