-- Prove2me | Definitions.hex_16.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Residue
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Residue
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T00:43:55.690136+00:00
-- url     : https://prove2.me/theorems/166e4cae-1228-447a-b79c-f1017ffa6a78
-- title:
--   Residue
-- statement:
--   Definitions and structural lemmas for Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/Residue.lean

import Definitions.hex_ca.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Resolvent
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
def resid (a : Fin n → ℂ) (s : Fin n) : ℂ := ∏ s' ∈ univ.erase s, (a s - a s' + 1) / (a s - a s')
def ratioV (μ : Fin n → ℝ) (s : Fin n) : ℝ := ∏ s' ∈ univ.erase s, (μ s + 1 - μ s') / (μ s - μ s')
def ratioVd (μ : Fin n → ℝ) (s : Fin n) : ℝ := ∏ s' ∈ univ.erase s, (μ s - 1 - μ s') / (μ s - μ s')
end ReciprocityTheory.ChartRestriction.DS


