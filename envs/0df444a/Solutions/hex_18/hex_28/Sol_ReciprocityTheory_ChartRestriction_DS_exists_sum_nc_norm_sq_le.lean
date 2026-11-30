-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_sum_nc_norm_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:28:25.534863+00:00
-- url     : https://prove2.me/submissions/33d9e6f3-9327-4916-8f9c-938aeeb7c855

import Definitions.hex_2d.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_WeightBound
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_75.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_NcBound
import Theorems.hex_4a.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_re_inner_casimir_eq
import Theorems.hex_d9.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_re_inner_smul_self
import Theorems.hex_4e.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_comm
import Theorems.hex_7f.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_exists_re_inner_casimirK_layer_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Unitary
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
private theorem casimir_eq_smul_on_layer {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M}
    (hE : IsGlRep E) {V : Submodule ℂ M} {c : ℝ} (hc : ∀ v ∈ V, casimir E v = (c : ℂ) • v) :
    ∀ k : ℕ, ∀ x ∈ layer ε E V k, casimir E x = (c : ℂ) • x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact hc x hx
  | succ k ih =>
    intro x hx
    have hle : layer ε E V (k + 1) ≤ LinearMap.ker (casimir E - (c : ℂ) • 1) := by
      show layer ε E V k ⊔ _ ≤ _
      refine sup_le (fun y hy => ?_) (iSup_le fun a => iSup_le fun b => iSup_le fun _ => ?_)
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, ih y hy]
        simp
      · rw [Submodule.map_le_iff_le_comap]
        intro y hy
        rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply]
        have e := congrArg (fun f => f y) (casimir_comm hE a b)
        simp only [Module.End.mul_apply] at e
        rw [e, ih y hy, map_smul]
        simp
    have h1 := hle hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
    simpa using h1
end Unitary
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) {E : Fin n → Fin n → Module.End ℂ M}
    (hE : IsGlRep E) (hU : IsInfUnitary ε E) {V : Submodule ℂ M} (hVf : FiniteDimensional ℂ V) (hVK : IsKStableSub ε E V) {c : ℝ}
    (hc : ∀ v ∈ V, casimir E v = (c : ℂ) • v) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ∀ x ∈ layer ε E V k,
      ∑ a, ∑ b ∈ univ.filter (fun b => ε a ≠ ε b), ‖E a b x‖ ^ 2 ≤
        ((R + √2 * k) ^ 2 - nsq (rhoC ε) - c) * ‖x‖ ^ 2 := by
  obtain ⟨R, hR, hK⟩ := exists_re_inner_casimirK_layer_le hE hU hVf hVK
  refine ⟨R, hR, fun k x hx => ?_⟩
  have h1 := re_inner_casimir_eq ε hU x
  rw [casimir_eq_smul_on_layer hE hc k x hx, re_inner_smul_self] at h1
  have h2 := hK k x hx
  nlinarith
end ReciprocityTheory.ChartRestriction.DS
