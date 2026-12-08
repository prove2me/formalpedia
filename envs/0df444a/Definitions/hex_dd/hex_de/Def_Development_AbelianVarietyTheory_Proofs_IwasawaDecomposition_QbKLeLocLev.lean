-- Prove2me | Definitions.hex_dd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QbKLeLocLev
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QbKLeLocLev
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T04:09:20.994393+00:00
-- url     : https://prove2.me/theorems/dddeb61f-7226-5c6c-b2c8-e1b7fd8f9765
-- title:
--   Qb KLe Loc Lev
-- statement:
--   Definitions and structural lemmas for Qb KLe Loc Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QbKLeLocLev.lean

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
open scoped TensorProduct Topology
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
attribute [local instance] rlt_top rlt_topRing
namespace GlobalTheory.Mem.Col2.TopCh
section Nhd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
end Nhd
end GlobalTheory.Mem.Col2.TopCh
end


