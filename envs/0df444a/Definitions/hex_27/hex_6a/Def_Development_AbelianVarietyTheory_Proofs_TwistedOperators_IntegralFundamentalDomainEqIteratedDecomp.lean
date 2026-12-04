-- Prove2me | Definitions.hex_27.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFundamentalDomainEqIteratedDecomp
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFundamentalDomainEqIteratedDecomp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:16:44.303585+00:00
-- url     : https://prove2.me/theorems/276a1a67-1779-54e1-9b02-dea3104684c8
-- title:
--   Integral Fundamental Domain Eq Iterated Decomp
-- statement:
--   Definitions and structural lemmas for Integral Fundamental Domain Eq Iterated Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralFundamentalDomainEqIteratedDecomp.lean

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CoordUnfold
end GlobalTheory.CoordUnfold
end


