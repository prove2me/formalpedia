-- Prove2me | Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:50:28.879061+00:00
-- url     : https://prove2.me/theorems/2059af3c-53f5-454c-9904-e8d1c13be574
-- title:
--   Verma Cone A
-- statement:
--   Definitions and structural lemmas for Verma Cone A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_f4.hex_7f.Def_Lemmata_SmulListSum_SmulListSum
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
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
section Core
variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
def vcGood (T : Fin n → Fin n → Module.End ℂ U) (P : (Fin n → ℝ) → Prop) : Set U :=
  {w | ∃ ν, P ν ∧ ∀ a, T a a w = ((ν a : ℝ) : ℂ) • w}
def vcMon (T : Fin n → Fin n → Module.End ℂ U) (v : U) : ℕ → Set U
  | 0 => {v}
  | k + 1 => {y | ∃ a b, a < b ∧ ∃ x ∈ vcMon T v k, y = T a b x}
def vcMonAll (T : Fin n → Fin n → Module.End ℂ U) (v : U) : Set U := ⋃ k, vcMon T v k
def vcHt (β : Fin n → ℝ) : ℝ := ∑ a : Fin n, -((a : ℕ) : ℝ) * β a
def vcIter (A : Module.End ℂ U) (θ : ℕ → ℂ) (k0 : ℕ) : ℕ → Module.End ℂ U
  | 0 => 1
  | i + 1 => (A - θ (k0 + i) • 1) * vcIter A θ k0 i
end Core
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


