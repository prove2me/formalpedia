-- Prove2me | Definitions.hex_fa.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrderStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrderStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:19:55.815272+00:00
-- url     : https://prove2.me/theorems/fa16abb9-f7c5-5178-9966-bd84d220c0ac
-- title:
--   Ample Rigid Finite Order Statement
-- statement:
--   Definitions and structural lemmas for Ample Rigid Finite Order Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidFiniteOrderStatement.lean

import Mathlib
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrder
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


