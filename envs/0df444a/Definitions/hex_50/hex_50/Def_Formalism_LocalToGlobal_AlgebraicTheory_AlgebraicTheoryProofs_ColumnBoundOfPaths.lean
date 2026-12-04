-- Prove2me | Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T04:42:09.682657+00:00
-- url     : https://prove2.me/theorems/5050bc73-a048-5e2b-9dc9-301bbd0a024f
-- title:
--   Column Bound Of Paths
-- statement:
--   Definitions and structural lemmas for Column Bound Of Paths, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/ColumnBoundOfPaths.lean

import Definitions.hex_27.hex_91.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementStep
import Definitions.hex_25.hex_67.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_ValuationOfEntryBounds
import Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
import Definitions.hex_d7.hex_40.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_PairBoundsBalanceCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Formalism.L2.AlgTh
open Formalism.DivisionValues (vw PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols)
open Formalism.L2.DIV (PathData EmbAt IsExpansion ColsInt RowsInt LastInt UnitsInt StabDvd)
open Formalism.AtG (PerBd colRhs)
end Formalism.L2.AlgTh


