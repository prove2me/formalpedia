-- Prove2me | Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionCoefficientsPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionCoefficientsPullback
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T22:44:13.066825+00:00
-- url     : https://prove2.me/theorems/6f66770f-8e87-5ef8-8e81-414c58cb2986
-- title:
--   Transition Coefficients Pullback
-- statement:
--   Definitions and structural lemmas for Transition Coefficients Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransitionCoefficientsPullback.lean

import Mathlib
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
set_option autoImplicit false
namespace GlobalTheory.ChainPts.PullHT
end GlobalTheory.ChainPts.PullHT


