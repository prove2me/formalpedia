-- Prove2me | Definitions.hex_4d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleRigidifiedBundlePullbackUniversalTripleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleRigidifiedBundlePullbackUniversalTripleStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:12:37.219614+00:00
-- url     : https://prove2.me/theorems/4ddf2c5a-e013-5743-9f2d-6bfbeb18db24
-- title:
--   Rel Ample Rigidified Bundle Pullback Universal Triple Statement
-- statement:
--   Definitions and structural lemmas for Rel Ample Rigidified Bundle Pullback Universal Triple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleRigidifiedBundlePullbackUniversalTripleStatement.lean

import Mathlib
import Definitions.hex_1b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleRigidifiedBundlePullbackUniversalTriple
import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


