-- Prove2me | solution 1 for FredholmBanach.exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T21:34:03.928163+00:00
-- url     : https://prove2.me/submissions/37b56935-1517-4a47-83aa-6e34663c9eb5

import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension



namespace FredholmBanach

open Submodule

/-- Let `L : Λ × E → Z` be a surjective continuous linear map between real normed spaces whose
restriction `A = L ∘ inr : E → Z` to the second factor is Fredholm. Then there are a
finite-dimensional subspace `Λ₀ ⊆ Λ` with `dim Λ₀ = dim (Z ⧸ range A)`, a topological complement
`Λ₁` of `Λ₀` in `Λ`, and a topological complement `E₁` of `ker A` in `E`, such that
`(b, x) ↦ L (b, x)` is a bijection `Λ₀ × E₁ → Z`. -/
theorem exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Λ × E →L[ℝ] Z) (hL : L.range = ⊤)
    (hA : (L.comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm) :
    ∃ (Λ₁ Λ₀ : Submodule ℝ Λ) (E₁ : Submodule ℝ E),
      IsTopCompl Λ₁ Λ₀ ∧ IsTopCompl (L.comp (ContinuousLinearMap.inr ℝ Λ E)).ker E₁ ∧
      FiniteDimensional ℝ Λ₀ ∧
      Module.finrank ℝ Λ₀ =
        Module.finrank ℝ (Z ⧸ (L.comp (ContinuousLinearMap.inr ℝ Λ E)).range) ∧
      Function.Bijective (fun v : Λ₀ × E₁ => L ((v.1 : Λ), (v.2 : E))) := by
  set A := L.comp (ContinuousLinearMap.inr ℝ Λ E) with hAdef
  set R := A.range with hRdef
  haveI : Module.Finite ℝ (Z ⧸ R) := hA.finite_coker
  set f : Λ →ₗ[ℝ] Z ⧸ R :=
    R.mkQ ∘ₗ ((L.comp (ContinuousLinearMap.inl ℝ Λ E)) : Λ →ₗ[ℝ] Z) with hfdef
  have hAx : ∀ x : E, L (0, x) = A x := fun x => rfl
  have hLsplit : ∀ b : Λ, ∀ x : E, L (b, x) = L (b, 0) + A x := by
    intro b x
    rw [← hAx, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hfsurj : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    obtain ⟨z, rfl⟩ := R.mkQ_surjective u
    obtain ⟨⟨b, x⟩, hbx⟩ : z ∈ L.range := by rw [hL]; trivial
    refine ⟨b, ?_⟩
    have hmem : A x ∈ R := ⟨x, rfl⟩
    have hbx' : L (b, x) = z := hbx
    have e1 : L (b, x) = L (b, 0) + A x := hLsplit _ _
    have e2 : R.mkQ (A x) = 0 := (Submodule.Quotient.mk_eq_zero R).2 hmem
    show R.mkQ (L (b, 0)) = R.mkQ z
    rw [← hbx', e1, map_add, e2, add_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f hfsurj
  have hgf : ∀ u, f (g u) = u := fun u => congrArg (fun φ => φ u) hg
  have hginj : Function.Injective g := fun u v h => by rw [← hgf u, ← hgf v, h]
  set Λ₀ := LinearMap.range g with hΛ₀
  haveI hfin : FiniteDimensional ℝ Λ₀ := LinearMap.finiteDimensional_range g
  obtain ⟨Λ₁, hΛ⟩ := (Submodule.ClosedComplemented.of_finiteDimensional Λ₀).exists_isTopCompl
  obtain ⟨E₁, hE⟩ := hA.closedComplemented_ker.exists_isTopCompl
  refine ⟨Λ₁, Λ₀, E₁, hΛ.symm, hE, hfin, LinearMap.finrank_range_of_inj hginj, ?_, ?_⟩
  · -- injective
    rintro ⟨⟨b, hb⟩, ⟨x, hx⟩⟩ ⟨⟨b', hb'⟩, ⟨x', hx'⟩⟩ h
    simp only at h
    have h0 : L (b - b', x - x') = 0 := by
      rw [← Prod.mk_sub_mk, map_sub, h, sub_self]
    have hbb : b - b' ∈ Λ₀ := Λ₀.sub_mem hb hb'
    have hxx : x - x' ∈ E₁ := E₁.sub_mem hx hx'
    have hf0 : f (b - b') = 0 := by
      have hmem : A (x - x') ∈ R := ⟨x - x', rfl⟩
      have e1 : L (b - b', x - x') = L (b - b', 0) + A (x - x') := hLsplit _ _
      have e2 : R.mkQ (A (x - x')) = 0 := (Submodule.Quotient.mk_eq_zero R).2 hmem
      have e3 : f (b - b') = R.mkQ (L (b - b', 0)) := rfl
      rw [e3, ← add_zero (R.mkQ (L (b - b', 0))), ← e2, ← map_add, ← e1, h0, map_zero, e2]
    obtain ⟨u, hu⟩ := hbb
    have hu0 : u = 0 := by rw [← hgf u, hu, hf0]
    have hb0 : b - b' = 0 := by rw [← hu, hu0, map_zero]
    have hAx0 : A (x - x') = 0 := by rw [← hAx, ← hb0, h0]
    have hker : x - x' ∈ A.ker := hAx0
    have hx0 : x - x' = 0 := by
      have := hE.isCompl.disjoint
      rw [Submodule.disjoint_def] at this
      exact this _ hker hxx
    ext
    · exact sub_eq_zero.1 hb0
    · exact sub_eq_zero.1 hx0
  · -- surjective
    intro z
    set b := g (R.mkQ z)
    have hzR : z - L (b, 0) ∈ R := by
      rw [← Submodule.Quotient.mk_eq_zero R, Submodule.Quotient.mk_sub]
      have : f b = R.mkQ z := hgf _
      simp only [hfdef, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_comp', ContinuousLinearMap.inl_apply] at this
      rw [Submodule.mkQ_apply] at this
      rw [this, Submodule.mkQ_apply, sub_self]
    obtain ⟨x, hx⟩ := hzR
    have hx' : A x = z - L (b, 0) := hx
    have hxtop : x ∈ A.ker ⊔ E₁ := by rw [hE.isCompl.sup_eq_top]; trivial
    obtain ⟨k, hk, x₁, hx₁, hkx⟩ := Submodule.mem_sup.1 hxtop
    refine ⟨(⟨b, LinearMap.mem_range_self g _⟩, ⟨x₁, hx₁⟩), ?_⟩
    simp only
    have hk0 : A k = 0 := hk
    have : A x₁ = A x := by rw [← hkx, map_add, hk0, zero_add]
    rw [hLsplit, this, hx']
    abel

end FredholmBanach

open FredholmBanach

theorem solution
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Λ × E →L[ℝ] Z) (hL : L.range = ⊤)
    (hA : (L.comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm) :
    ∃ (Λ₁ Λ₀ : Submodule ℝ Λ) (E₁ : Submodule ℝ E),
      Submodule.IsTopCompl Λ₁ Λ₀ ∧ Submodule.IsTopCompl (L.comp (ContinuousLinearMap.inr ℝ Λ E)).ker E₁ ∧
      FiniteDimensional ℝ Λ₀ ∧
      Module.finrank ℝ Λ₀ =
        Module.finrank ℝ (Z ⧸ (L.comp (ContinuousLinearMap.inr ℝ Λ E)).range) ∧
      Function.Bijective (fun v : Λ₀ × E₁ => L ((v.1 : Λ), (v.2 : E))) :=
  exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm L hL hA
