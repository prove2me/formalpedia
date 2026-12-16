-- Prove2me | Definitions.hex_1e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigidStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigidStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:55:04.317362+00:00
-- url     : https://prove2.me/theorems/1e26851b-badd-5261-a9ce-2c2b7d918682
-- title:
--   Ample Rigid Level Rigid Statement
-- statement:
--   Definitions and structural lemmas for Ample Rigid Level Rigid Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidLevelRigidStatement.lean

import Mathlib
import Definitions.hex_30.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigid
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


