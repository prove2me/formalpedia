-- Prove2me | Definitions.hex_d1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSerreAmpleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSerreAmpleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:05:01.449338+00:00
-- url     : https://prove2.me/theorems/d1bbcf60-157f-5062-b2bf-5c7e83d2ca35
-- title:
--   Ample Rigid Serre Ample Statement
-- statement:
--   Definitions and structural lemmas for Ample Rigid Serre Ample Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidSerreAmpleStatement.lean

import Mathlib
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSerreAmple
import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AmpleRigid
attribute [local instance] Over.cartesianMonoidalCategory


