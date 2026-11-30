-- Prove2me | Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T00:29:52.211108+00:00
-- url     : https://prove2.me/theorems/31362a3c-dbcc-4915-ab74-2b3de525ae39
-- title:
--   Casimir KKhw Vec
-- statement:
--   Definitions and structural lemmas for Casimir KKhw Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirAlgebra/CasimirKKhwVec.lean

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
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
def hwTerm (μ : Fin n → ℝ) (a b : Fin n) : ℝ :=
  if a = b then μ a * μ a else if a < b then μ a - μ b else 0
section Alg
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
end Alg
section Alg
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
end Alg
end ReciprocityTheory.ChartRestriction.DS


