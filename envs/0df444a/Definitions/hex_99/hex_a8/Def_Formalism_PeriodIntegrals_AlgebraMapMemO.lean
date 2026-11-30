-- Prove2me | Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
-- name    : Formalism_PeriodIntegrals_AlgebraMapMemO
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:38:57.760158+00:00
-- url     : https://prove2.me/theorems/99a8da75-2fe0-4614-a054-b8ac659ea440
-- title:
--   Algebra Map Mem O
-- statement:
--   Definitions and structural lemmas for Algebra Map Mem O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean

import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel MeasureTheory
open Formalism.MainNotions.S.Loc
namespace PI.LocHerm.SlopeTestRemainingChoices
open Polynomial Topology
section Top
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
end Top
section Top2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E)
end Top2
section Top3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
end Top3
end PI.LocHerm.SlopeTestRemainingChoices


