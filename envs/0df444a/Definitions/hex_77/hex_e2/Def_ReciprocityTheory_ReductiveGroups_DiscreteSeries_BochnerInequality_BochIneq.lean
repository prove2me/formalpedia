-- Prove2me | Definitions.hex_77.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_BochIneq
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_BochIneq
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T01:09:23.561463+00:00
-- url     : https://prove2.me/theorems/77e2880b-8fbf-477f-8f7e-d47bb2901a3a
-- title:
--   Boch Ineq
-- statement:
--   Definitions and structural lemmas for Boch Ineq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/BochIneq.lean

import Definitions.hex_2a.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CrossOpSlotBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Boch
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
end Boch
end ReciprocityTheory.ChartRestriction.DS


