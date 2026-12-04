-- Prove2me | Definitions.hex_8d.hex_81.Def_Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog
-- name    : Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:20:15.231219+00:00
-- url     : https://prove2.me/theorems/8d81e5ce-8ca6-5dee-856e-417413d0dbd1
-- title:
--   Max Slope Orthogonal Neg Log
-- statement:
--   Definitions and structural lemmas for Max Slope Orthogonal Neg Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MaxSlopeOrthogonalNegLog.lean

import Mathlib
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_5d.hex_6d.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_SpanMuMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
section F3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable [IsTotallyComplex K] {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
end F3
section F3b
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
end F3b
end Formalism.L2.Col


