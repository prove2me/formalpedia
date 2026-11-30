-- Prove2me | Definitions.hex_bf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonality
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonality
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:21:42.973045+00:00
-- url     : https://prove2.me/theorems/bf24f91f-7137-4aec-a786-de4acdac19e2
-- title:
--   Sum Irr Char One Mul Irr Char Column Orthogonality
-- statement:
--   Definitions and structural lemmas for Sum Irr Char One Mul Irr Char Column Orthogonality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumIrrCharOneMulIrrCharColumnOrthogonality.lean

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
namespace GlobalTheory.ColumnOrth
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
end GlobalTheory.ColumnOrth


