-- Prove2me | Definitions.hex_9a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraBaseChangeIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraBaseChangeIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:02.267335+00:00
-- url     : https://prove2.me/theorems/9a1ee315-07c7-5404-b82f-dfea12fa8acb
-- title:
--   Lie Algebra Base Change Iso Statement
-- statement:
--   Definitions and structural lemmas for Lie Algebra Base Change Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieAlgebraBaseChangeIsoStatement.lean

import Mathlib
import Definitions.hex_b2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraBaseChangeIso
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.RealMult.Obj
attribute [local instance] Over.cartesianMonoidalCategory


