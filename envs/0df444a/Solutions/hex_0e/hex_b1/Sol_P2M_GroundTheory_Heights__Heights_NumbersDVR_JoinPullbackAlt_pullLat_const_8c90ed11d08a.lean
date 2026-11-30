-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinPullbackAlt_pullLat_const_8c90ed11d08a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:47:30.795616+00:00
-- url     : https://prove2.me/submissions/b7702710-c33a-444e-bf04-6ba395bb0e86

import Mathlib
import Definitions.hex_ce.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerRest
import Definitions.hex_3f.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing div_mem_chartRing exists_pow_mul_mem_chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg joinCoord restrictChart IsPull SameGeneric)
open GroundTheory.Heights₂.Heights.NumbersDVR.JoinPullbackAlt
variable (O : Type*) [CommRing O] {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {K K' : Type} [Fintype K] [Fintype K'] {ι : K → Type} {ι' : K' → Type}
  [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.JoinPullbackAlt
theorem _root_.solution [IsDomain O] (x : (Σ k, ι k) → Ω) (z : (Σ k, ι' k) → Ω)
    (E E' : ChartBundle O (mseg x) N V) (s : ∀ k : K ⊕ K', Sum.elim ι ι' k)
    (h : ∀ v ∈ E.lat (restrictChart s), ∃ c : O, c ≠ 0 ∧ algebraMap O Ω c • v ∈ E'.lat (restrictChart s))
    (v : V) (hv : v ∈ pullLat O x z E s) :
    ∃ c : O, c ≠ 0 ∧ algebraMap O Ω c • v ∈ pullLat O x z E' s := by
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨a, ha, e, he, rfl⟩ := hv
    obtain ⟨c, hc, hce⟩ := h e he
    refine ⟨c, hc, ?_⟩
    rw [smul_comm]
    exact AddSubgroup.subset_closure ⟨a, ha, _, hce, rfl⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact zero_mem _⟩
  | add v w _ _ hv hw =>
    obtain ⟨c₁, hc₁, h₁⟩ := hv
    obtain ⟨c₂, hc₂, h₂⟩ := hw
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    have e : algebraMap O Ω (c₁ * c₂) • (v + w) =
        algebraMap O Ω c₂ • (algebraMap O Ω c₁ • v) + algebraMap O Ω c₁ • (algebraMap O Ω c₂ • w) := by
      rw [smul_add, smul_smul, smul_smul, map_mul, mul_comm (algebraMap O Ω c₂)]
    rw [e]
    exact add_mem (pullLat_stable O x z E' s _ (Subalgebra.algebraMap_mem _ _) _ h₁)
      (pullLat_stable O x z E' s _ (Subalgebra.algebraMap_mem _ _) _ h₂)
  | neg v _ hv =>
    obtain ⟨c, hc, h⟩ := hv
    exact ⟨c, hc, by rw [smul_neg]; exact neg_mem h⟩
end GroundTheory.Heights₂.Heights.NumbersDVR.JoinPullbackAlt
