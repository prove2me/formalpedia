-- Prove2me | Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:06:22.733881+00:00
-- url     : https://prove2.me/theorems/0d77fd3d-128e-476e-928c-4b24ea123510
-- title:
--   Prod Shc Sq Eq Jac Pow
-- statement:
--   Definitions and structural lemmas for Prod Shc Sq Eq Jac Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ProdShcSqEqJacPow.lean

import Definitions.hex_a4.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPaHadApply
import Definitions.hex_5b.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ShcAdC
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PolarJacobianDeterminant
end PolarJacobianDeterminant
end ReciprocityTheory.ChartRestriction.DS


