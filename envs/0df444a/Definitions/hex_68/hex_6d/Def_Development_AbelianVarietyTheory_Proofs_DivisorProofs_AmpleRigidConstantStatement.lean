-- Prove2me | Definitions.hex_68.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidConstantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidConstantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:21:50.126858+00:00
-- url     : https://prove2.me/theorems/686debaa-86a5-5988-aee5-d3865d95981b
-- title:
--   Ample Rigid Constant Statement
-- statement:
--   Definitions and structural lemmas for Ample Rigid Constant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidConstantStatement.lean

import Mathlib
import Definitions.hex_d6.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidConstant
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


