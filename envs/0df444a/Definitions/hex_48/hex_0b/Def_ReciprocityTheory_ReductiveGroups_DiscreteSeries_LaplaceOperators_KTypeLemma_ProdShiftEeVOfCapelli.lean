-- Prove2me | Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:54:02.759318+00:00
-- url     : https://prove2.me/theorems/480b0770-feaf-457e-a5b0-39620a53470c
-- title:
--   Prod Shift Ee VOf Capelli
-- statement:
--   Definitions and structural lemmas for Prod Shift Ee VOf Capelli, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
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
def IsPolyN {X : Type*} [AddCommGroup X] [Module ℂ X] (F : ℂ → X) (N : ℕ) : Prop :=
  ∃ c : ℕ → X, ∀ x, F x = ∑ k ∈ range N, x ^ k • c k
section Poly
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
theorem IsPolyN.map {F : ℂ → X} {N : ℕ} (hF : IsPolyN F N) (L : X →ₗ[ℂ] Y) :
    IsPolyN (fun x => L (F x)) N := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨fun k => L (c k), fun x => ?_⟩
  beta_reduce
  rw [hc, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul L _ _
end Poly
section Capelli
variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
end Capelli
section Main
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {m : ℕ}
def adjVec (E : Fin (m + 1) → Fin (m + 1) → Module.End ℂ M) (f : Fin (m + 1) → M) (ω : ℂ) :
    Fin (m + 1) → M :=
  fun b => ∑ c : Fin (m + 1), ((-1 : ℂ) ^ ((b : ℕ) + (c : ℕ))) • Capelli.cminor E b.succAbove c.succAbove (ω - 1) (f c)
end Main
section Main
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {m : ℕ}
def shiftPoly (θ : Fin (m + 1) → ℝ) : Polynomial ℂ :=
  ∏ t, (Polynomial.X + Polynomial.C ((θ t : ℝ) : ℂ))
end Main
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


