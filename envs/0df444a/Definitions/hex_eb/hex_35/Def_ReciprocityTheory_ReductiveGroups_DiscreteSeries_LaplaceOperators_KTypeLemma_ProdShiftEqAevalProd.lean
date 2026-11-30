-- Prove2me | Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:01:21.914327+00:00
-- url     : https://prove2.me/theorems/eb35bdde-bf4f-43e0-a46d-2898e48a660c
-- title:
--   Prod Shift Eq Aeval Prod
-- statement:
--   Definitions and structural lemmas for Prod Shift Eq Aeval Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Gen
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}
end Gen
section Poly
variable {X' : Type*} [AddCommGroup X'] [Module ℂ X']
end Poly
section Xs
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}
def k3bP (θ : Fin n → ℝ) (s : Fin n) : ℂ[X] := ∏ t ∈ univ.erase s, (X - C ((θ t : ℝ) : ℂ))
end Xs
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


