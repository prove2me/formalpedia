-- Prove2me | solution 1 for CopylessCRA.minimal_subquotient
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:21:35.703625+00:00
-- url     : https://prove2.me/submissions/9871edc9-ec63-4845-9411-6727c433d711

import Mathlib
import Definitions.hex_8d.hex_b5.Def_CopylessCRA_IsRep
open Matrix

open CopylessCRA

namespace P2M_2cfb6e6c

/-- The observation map `v ↦ (u ↦ λ M_u v)`. -/
noncomputable def obs {α ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℚ)
    (M : α → Matrix ι ι ℚ) : (ι → ℚ) →ₗ[ℚ] (List α → ℚ) where
  toFun v := fun u => lam ⬝ᵥ (wordMat M u *ᵥ v)
  map_add' x y := by funext u; simp [Matrix.mulVec_add, dotProduct_add]
  map_smul' c x := by funext u; simp [Matrix.mulVec_smul, dotProduct_smul]

lemma obs_apply {α ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℚ)
    (M : α → Matrix ι ι ℚ) (v : ι → ℚ) (u : List α) :
    obs lam M v u = lam ⬝ᵥ (wordMat M u *ᵥ v) := rfl

lemma wordMat_append {α ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℚ)
    (u w : List α) : wordMat M (u ++ w) = wordMat M u * wordMat M w := by
  simp [wordMat, List.map_append, List.prod_append]

lemma wordMat_nil {α ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℚ) :
    wordMat M ([] : List α) = 1 := by
  simp [wordMat]

lemma wordMat_cons {α ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℚ)
    (a : α) (w : List α) : wordMat M (a :: w) = M a * wordMat M w := by
  simp [wordMat]

lemma obs_injective {α ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℚ)
    (M : α → Matrix ι ι ℚ)
    (h : Submodule.span ℚ (Set.range fun w : List α => Matrix.vecMul lam (wordMat M w)) = ⊤) :
    Function.Injective (obs lam M) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have key : ∀ x ∈ Submodule.span ℚ (Set.range fun w : List α => Matrix.vecMul lam (wordMat M w)),
      x ⬝ᵥ v = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      rw [← Matrix.dotProduct_mulVec]
      exact congrFun hv w
    | zero => simp
    | add x y _ _ hx hy => simp [add_dotProduct, hx, hy]
    | smul c x _ hx => simp [smul_dotProduct, hx]
  have := key v (h ▸ Submodule.mem_top)
  exact dotProduct_self_eq_zero.mp this

lemma quotOp_mk {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (B : Module.End F V)
    (W N : Submodule F V) (hW : ∀ h ∈ W, B h ∈ W) (hN : ∀ h ∈ N, B h ∈ N) (h : W) :
    quotOp B W N hW hN (Submodule.Quotient.mk h) = Submodule.Quotient.mk ⟨B h, hW h h.2⟩ := rfl

end P2M_2cfb6e6c

open P2M_2cfb6e6c

theorem solution {α ι : Type*} [Fintype ι] [DecidableEq ι] (f : List α → ℚ)
    (lam' : ι → ℚ) (M' : α → Matrix ι ι ℚ) (γ' : ι → ℚ) (hrep' : IsRep f lam' M' γ')
    {d : ℕ} (lam : Fin d → ℚ) (M : α → Matrix (Fin d) (Fin d) ℚ) (γ : Fin d → ℚ)
    (hrep : IsRep f lam M γ) (hmin : IsMinimalRep lam M γ) :
    ∃ (hW : ∀ a, ∀ h ∈ reachSpan M' γ', Matrix.toLin' (M' a) h ∈ reachSpan M' γ')
      (hN : ∀ a, ∀ h ∈ reachSpan M' γ' ⊓ unobservable lam' M',
        Matrix.toLin' (M' a) h ∈ reachSpan M' γ' ⊓ unobservable lam' M'),
      (∃ e : (reachSpan M' γ' ⧸ (reachSpan M' γ' ⊓ unobservable lam' M').comap
          (reachSpan M' γ').subtype) ≃ₗ[ℚ] (Fin d → ℚ),
        (∀ w : List α, e (Submodule.Quotient.mk
            ⟨wordMat M' w *ᵥ γ', Submodule.subset_span ⟨w, rfl⟩⟩) = wordMat M w *ᵥ γ) ∧
        (∀ a, e.toLinearMap ∘ₗ quotOp (Matrix.toLin' (M' a)) (reachSpan M' γ')
            (reachSpan M' γ' ⊓ unobservable lam' M') (hW a) (hN a) =
          Matrix.toLin' (M a) ∘ₗ e.toLinearMap) ∧
        (∀ h : reachSpan M' γ', lam ⬝ᵥ e (Submodule.Quotient.mk h) = lam' ⬝ᵥ (h : ι → ℚ))) ∧
      ((∀ a, IsUnit (M' a)) → ∀ a, IsUnit (M a)) := by
  set W := reachSpan M' γ' with hWdef
  -- invariance of W
  have hW : ∀ a, ∀ h ∈ W, Matrix.toLin' (M' a) h ∈ W := by
    intro a h hh
    have hle : Submodule.map (Matrix.toLin' (M' a)) W ≤ W := by
      rw [hWdef, reachSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨a :: w, ?_⟩
      simp [Matrix.toLin'_apply, wordMat_cons, Matrix.mulVec_mulVec]
    exact hle ⟨h, hh, rfl⟩
  have hN : ∀ a, ∀ h ∈ W ⊓ unobservable lam' M',
      Matrix.toLin' (M' a) h ∈ W ⊓ unobservable lam' M' := by
    intro a h hh
    rw [Submodule.mem_inf] at hh ⊢
    refine ⟨hW a h hh.1, ?_⟩
    intro v
    have := hh.2 (v ++ [a])
    rw [wordMat_append, wordMat_cons, wordMat_nil, mul_one] at this
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using this
  -- observation maps
  have hinj := obs_injective lam M hmin.1
  have hgen : ∀ w : List α, obs lam' M' (wordMat M' w *ᵥ γ') = obs lam M (wordMat M w *ᵥ γ) := by
    intro w
    funext u
    simp only [obs_apply, Matrix.mulVec_mulVec, ← wordMat_append]
    rw [← hrep', ← hrep]
  have hrange : ∀ h : W, obs lam' M' (h : ι → ℚ) ∈ LinearMap.range (obs lam M) := by
    have hle : Submodule.map (obs lam' M') W ≤ LinearMap.range (obs lam M) := by
      rw [hWdef, reachSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨wordMat M w *ᵥ γ, (hgen w).symm⟩
    intro h
    exact hle ⟨h, h.2, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : W →ₗ[ℚ] (Fin d → ℚ), ∀ h, obs lam M (ψ h) = obs lam' M' (h : ι → ℚ) := by
    refine ⟨(LinearEquiv.ofInjective (obs lam M) hinj).symm.toLinearMap ∘ₗ
      (LinearMap.codRestrict (LinearMap.range (obs lam M)) ((obs lam' M').comp W.subtype) hrange), ?_⟩
    intro h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  -- properties of ψ
  have hψgen : ∀ w : List α, ψ ⟨wordMat M' w *ᵥ γ', Submodule.subset_span ⟨w, rfl⟩⟩ =
      wordMat M w *ᵥ γ := by
    intro w
    apply hinj
    rw [hψ]
    exact hgen w
  have hψsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hmin.2, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact ⟨_, hψgen w⟩
  have hψker : LinearMap.ker ψ = (W ⊓ unobservable lam' M').comap W.subtype := by
    ext h
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.mem_inf]
    constructor
    · intro hh
      refine ⟨h.2, ?_⟩
      intro v
      have := congrFun (hψ h) v
      rw [hh, map_zero] at this
      simpa [obs_apply] using this.symm
    · intro hh
      apply hinj
      rw [hψ, map_zero]
      funext v
      simpa [obs_apply] using hh.2 v
  have hψop : ∀ a (h : W), ψ ⟨Matrix.toLin' (M' a) h, hW a h h.2⟩ = M a *ᵥ ψ h := by
    intro a h
    apply hinj
    rw [hψ]
    funext u
    have h1 := congrFun (hψ h) (u ++ [a])
    simp only [obs_apply] at h1 ⊢
    simp only [wordMat_append, wordMat_cons, wordMat_nil, mul_one] at h1
    rw [Matrix.mulVec_mulVec, h1, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  have hψlam : ∀ h : W, lam ⬝ᵥ ψ h = lam' ⬝ᵥ (h : ι → ℚ) := by
    intro h
    have := congrFun (hψ h) []
    simpa [obs_apply, wordMat_nil] using this
  refine ⟨hW, hN, ?_, ?_⟩
  · let e := (Submodule.quotEquivOfEq _ _ hψker.symm).trans (ψ.quotKerEquivOfSurjective hψsurj)
    have he : ∀ h : W, e (Submodule.Quotient.mk h) = ψ h := by
      intro h
      show (ψ.quotKerEquivOfSurjective hψsurj)
        ((Submodule.quotEquivOfEq _ _ hψker.symm) (Submodule.Quotient.mk h)) = ψ h
      rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
    refine ⟨e, ?_, ?_, ?_⟩
    · intro w
      rw [he]
      exact hψgen w
    · intro a
      apply Submodule.linearMap_qext
      refine LinearMap.ext fun h => ?_
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe]
      rw [quotOp_mk, he, he]
      exact (hψop a h).trans (Matrix.toLin'_apply _ _).symm
    · intro h
      rw [he]
      exact hψlam h
  · intro hunit a
    have hinj' : Function.Injective (M' a).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr (hunit a)
    let R : W →ₗ[ℚ] W := (Matrix.toLin' (M' a)).restrict (hW a)
    have hRinj : Function.Injective R := by
      intro x y hxy
      apply Subtype.ext
      apply hinj'
      have := congrArg Subtype.val hxy
      simpa [R, LinearMap.restrict_apply, Matrix.toLin'_apply] using this
    have hRsurj : Function.Surjective R := LinearMap.injective_iff_surjective.mp hRinj
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro v
    obtain ⟨h₀, rfl⟩ := hψsurj v
    obtain ⟨h₁, rfl⟩ := hRsurj h₀
    refine ⟨ψ h₁, ?_⟩
    rw [← hψop a h₁]
    rfl
