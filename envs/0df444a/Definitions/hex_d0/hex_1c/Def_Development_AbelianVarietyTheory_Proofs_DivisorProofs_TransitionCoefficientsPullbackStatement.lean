-- Prove2me | Definitions.hex_d0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionCoefficientsPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionCoefficientsPullbackStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:06:15.172509+00:00
-- url     : https://prove2.me/theorems/d01ce37c-1c04-5a5e-863d-4ff4566ebc47
-- title:
--   Transition Coefficients Pullback Statement
-- statement:
--   Definitions and structural lemmas for Transition Coefficients Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransitionCoefficientsPullbackStatement.lean

import Mathlib
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionCoefficientsPullback
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLeOfClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.QCoh GlobalTheory.ChainPts GlobalTheory.ChainPts.PullHT
open Formalism.MainNotions.DIV.Cons (intO)


