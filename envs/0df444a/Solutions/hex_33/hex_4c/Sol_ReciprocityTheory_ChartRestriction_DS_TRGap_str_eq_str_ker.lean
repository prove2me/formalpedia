-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.str_eq_str_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:51.363909+00:00
-- url     : https://prove2.me/submissions/b12d63ba-a13b-4fbe-a40e-bac1e162671b

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Trace
import Definitions.hex_48.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceEqTraceRestrictOfRangeLe
import Theorems.hex_39.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_trace_eq_add_of_isCompl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (Dl Γ B : Y →ₗ[ℂ] Y) (hD : ∀ x y, inner ℂ (Dl x) y = inner ℂ x (Dl y))
    (hΓD : ∀ x, Γ (Dl x) = -Dl (Γ x)) (hBD : ∀ x, B (Dl x) = Dl (B x)) :
    ∃ hk : ∀ x ∈ LinearMap.ker Dl, (Γ ∘ₗ B) x ∈ LinearMap.ker Dl,
      LinearMap.trace ℂ Y (Γ ∘ₗ B) = LinearMap.trace ℂ (LinearMap.ker Dl) ((Γ ∘ₗ B).restrict hk) := by
  have hDΓ : ∀ y, Dl (Γ y) = -Γ (Dl y) := fun y => by rw [hΓD, neg_neg]
  have hk : ∀ x ∈ LinearMap.ker Dl, (Γ ∘ₗ B) x ∈ LinearMap.ker Dl := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [LinearMap.comp_apply, hDΓ, ← hBD, hx, map_zero, map_zero, neg_zero]
  refine ⟨hk, ?_⟩
  have hsym : Dl.IsSymmetric := hD
  have hkr : IsCompl (LinearMap.ker Dl) (LinearMap.range Dl) := by
    have := (Submodule.isCompl_orthogonal (LinearMap.range Dl)).symm
    rwa [hsym.orthogonal_range] at this
  have hV : ∀ x ∈ LinearMap.range Dl, (Γ ∘ₗ B) x ∈ LinearMap.range Dl := by
    rintro _ ⟨y, rfl⟩
    refine ⟨-Γ (B y), ?_⟩
    rw [map_neg, hDΓ, neg_neg, LinearMap.comp_apply, hBD]
  rw [trace_eq_add_of_isCompl _ hkr hk hV]
  suffices h0 : LinearMap.trace ℂ (LinearMap.range Dl) ((Γ ∘ₗ B).restrict hV) = 0 by
    rw [h0, add_zero]
  have hDV : ∀ x ∈ LinearMap.range Dl, Dl x ∈ LinearMap.range Dl := fun x _ => LinearMap.mem_range_self Dl x
  have hΓV : ∀ x ∈ LinearMap.range Dl, Γ x ∈ LinearMap.range Dl := by
    rintro _ ⟨y, rfl⟩
    exact ⟨-Γ y, by rw [map_neg, hDΓ, neg_neg]⟩
  have hBV : ∀ x ∈ LinearMap.range Dl, B x ∈ LinearMap.range Dl := by
    rintro _ ⟨y, rfl⟩
    exact ⟨B y, (hBD y).symm⟩
  have hinj : Function.Injective (Dl.restrict hDV) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : (v : Y) ∈ LinearMap.ker Dl := by
      rw [LinearMap.mem_ker]
      have := congrArg Subtype.val (LinearMap.mem_ker.1 hv)
      simpa using this
    exact Subtype.ext (Submodule.disjoint_def.1 hkr.disjoint _ hv' v.2)
  set e := LinearEquiv.ofInjectiveEndo (Dl.restrict hDV) hinj
  have hsplit : (Γ ∘ₗ B).restrict hV = Γ.restrict hΓV ∘ₗ B.restrict hBV := by
    ext v
    rfl
  have hconj : e.conj ((Γ ∘ₗ B).restrict hV) = -((Γ ∘ₗ B).restrict hV) := by
    ext v
    obtain ⟨w, rfl⟩ : ∃ w, v = e w := ⟨e.symm v, (e.apply_symm_apply v).symm⟩
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.neg_apply]
    show ((Dl.restrict hDV) ((Γ ∘ₗ B).restrict hV w) : Y) = -(((Γ ∘ₗ B).restrict hV (Dl.restrict hDV w)) : Y)
    simp only [LinearMap.restrict_apply, LinearMap.comp_apply]
    rw [hDΓ, ← hBD]
  have ht := LinearMap.trace_conj' ((Γ ∘ₗ B).restrict hV) e
  rw [hconj, map_neg] at ht
  linear_combination -ht / 2
end ReciprocityTheory.ChartRestriction.DS.TRGap
