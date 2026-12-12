-- Prove2me | Definitions.hex_b4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedGaloisLinearisationCarriesRigidificatiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedGaloisLinearisationCarriesRigidificatiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:39:25.741665+00:00
-- url     : https://prove2.me/theorems/b4338c57-b32e-5d43-ab4f-40bde10c9e58
-- title:
--   Rigidified Galois Linearisation Carries Rigidificati Statement
-- statement:
--   Definitions and structural lemmas for Rigidified Galois Linearisation Carries Rigidificati Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedGaloisLinearisationCarriesRigidificatiStatement.lean

import Mathlib
import Definitions.hex_df.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedGaloisLinearisationCarriesRigidificati
import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


