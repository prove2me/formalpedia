-- Prove2me | solution 1 for PositivityTheory.ThKF.Unit.one_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:47:08.528775+00:00
-- url     : https://prove2.me/submissions/d7b8298e-b51e-40dd-b677-5429fb158130

import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Theorems.hex_b2.hex_d0.Thm_PositivityTheory_ThKF_Unit_exists_greatest_proper_invariant_submodule_of_side
import Theorems.hex_31.hex_77.Thm_PositivityTheory_KReal_thAct_mk
import Theorems.hex_c1.hex_54.Thm_PositivityTheory_KReal_twAct_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Unit
open PositivityTheory.KReal
namespace PositivityTheory.ThKF.Unit
theorem _root_.solution {p q r s : ℕ} {c : ℂ} (τ : ℚ) {La : Ix r s → ℚ} (h : Side La (ThC p q r s c) (thAct p q r s c τ)) :
    One p q r s c := by
  obtain ⟨K, h1, h2, h3, h4⟩ := exists_greatest_proper_invariant_submodule_of_side h
  have sj : Function.Surjective (thMkC p q r s c) := Submodule.mkQ_surjective _
  have ak : ∀ W x, thMkC p q r s c (fockAct2 p q r s W x) =
      thAct p q r s c τ W (thMkC p q r s c x) - ((τ : ℂ) * W.trace) • thMkC p q r s c x := fun W x => by
    rw [thAct_mk, twAct_apply, map_add, map_smul, add_sub_cancel_right]
  refine ⟨K.comap (thMkC p q r s c), fun e => h1 (eq_top_iff.2 fun y _ => ?_), fun W x hx => ?_, fun N hN hs => ?_,
    fun β b1 b2 b3 x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := sj y
    exact (e ▸ Submodule.mem_top : x ∈ K.comap (thMkC p q r s c))
  · show thMkC p q r s c _ ∈ K
    rw [ak]
    exact K.sub_mem (h2 W _ hx) (K.smul_mem _ hx)
  · by_cases e : N.map (thMkC p q r s c) = ⊤
    · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨y, hy, e'⟩ : thMkC p q r s c x ∈ N.map (thMkC p q r s c) := e ▸ Submodule.mem_top
      have : x - y ∈ N := hN (show thMkC p q r s c (x - y) ∈ K by rw [map_sub, e', sub_self]; exact K.zero_mem)
      simpa using N.add_mem this hy
    · refine Or.inl (le_antisymm (Submodule.map_le_iff_le_comap.1 (h3 _ ?_ e)) hN)
      rintro W _ ⟨y, hy, rfl⟩
      exact ⟨_, by rw [twAct_apply]; exact N.add_mem (hs W y hy) (N.smul_mem _ hy), (thAct_mk ..).symm⟩
  · obtain ⟨σ, hσ⟩ := (thMkC p q r s c).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sj)
    have hd : ∀ x, σ (thMkC p q r s c x) - x ∈ coinvSub (act1 p q r s) (chiTr c) := fun x => by
      rw [← Submodule.Quotient.mk_eq_zero]
      show thMkC p q r s c _ = 0
      rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
    have k1 : coinvSub (act1 p q r s) (chiTr c) ≤ LinearMap.ker β := iSup_le fun Z => by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.ext fun y => b1 Z x y
    have k2 : ∀ y, coinvSub (act1 p q r s) (chiTr c) ≤ LinearMap.ker (β y) := fun y => iSup_le fun Z => by
      rintro _ ⟨x, rfl⟩
      exact b2 Z x y
    let β' : ThC p q r s c →ₗ⋆[ℂ] ThC p q r s c →ₗ[ℂ] ℂ := (β.compl₂ σ).comp σ
    have hβ' : ∀ x y, β' (thMkC p q r s c x) (thMkC p q r s c y) = β x y := fun x y => by
      show β (σ _) (σ _) = _
      have e1 := LinearMap.mem_ker.1 (k1 (hd x))
      have e2 := LinearMap.mem_ker.1 (k2 x (hd y))
      rw [map_sub, sub_eq_zero] at e1 e2
      rw [e1, e2]
    have := h4 β' (fun a b u v => by
      obtain ⟨u, rfl⟩ := sj u
      obtain ⟨v, rfl⟩ := sj v
      rw [thAct_mk, thAct_mk, hβ', hβ', twAct_apply, twAct_apply, map_add, map_add, LinearMap.add_apply, b3, map_smul (β u),
        LinearMap.map_smulₛₗ β, mul_add]
      congr 1
      by_cases e : a = b
      · subst e
        have : sameBlock a a := by cases a <;> trivial
        simp [Eab, epsB, this]
      · simp [Eab, trace_single_eq_of_ne, e, Ne.symm e]) _ hx
    exact LinearMap.ext fun y => by rw [← hβ', this]; rfl
end PositivityTheory.ThKF.Unit
