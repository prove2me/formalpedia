-- Prove2me | solution 1 for ChowFormsCH.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:10:24.023407+00:00
-- url     : https://prove2.me/submissions/52166a76-514c-4054-b36a-9ef94f32c27c

import Mathlib
import Definitions.hex_9b.hex_59.Def_ChowFormsCH_comps
import Definitions.hex_78.hex_c3.Def_ChowFormsCH_IsChowForm

set_option autoImplicit false

open ChowFormsCH

namespace P2M_30d179c6

open MvPolynomial

variable {K : Type} [Field K] {n r : ℕ}

/-- The linear substitution `u_{i,j} ↦ ∑_k u_{i,k} M_{k,j}`. -/
noncomputable def subst (r : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    MvPolynomial (Fin (r + 1) × Fin (n + 1)) K →ₐ[K]
      MvPolynomial (Fin (r + 1) × Fin (n + 1)) K :=
  MvPolynomial.aeval (fun ij : Fin (r + 1) × Fin (n + 1) =>
    ∑ k : Fin (n + 1), MvPolynomial.X (ij.1, k) * MvPolynomial.C (M k ij.2))

lemma subst_X (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (ij : Fin (r + 1) × Fin (n + 1)) :
    subst r M (X ij) = ∑ k : Fin (n + 1), X (ij.1, k) * C (M k ij.2) := by
  simp [subst]

lemma subst_C (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (c : K) :
    subst r M (C c) = C c := by
  simp [subst]

lemma subst_comp (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (subst r M).comp (subst r N) = subst r (M * N) := by
  apply MvPolynomial.algHom_ext
  intro ij
  simp only [AlgHom.comp_apply, subst_X, map_sum, map_mul, subst_C]
  simp only [Finset.sum_mul, Matrix.mul_apply, map_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul]

lemma subst_one : (subst r (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro ij
  simp only [subst_X, AlgHom.id_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ij.2]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma eval_subst (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (γ : Fin (r + 1) × Fin (n + 1) → K) (p : MvPolynomial (Fin (r + 1) × Fin (n + 1)) K) :
    eval γ (subst r M p) = eval (fun ij => ∑ k : Fin (n + 1), γ (ij.1, k) * M k ij.2) p := by
  have h : (MvPolynomial.aeval γ).comp (subst r M) =
      MvPolynomial.aeval (fun ij => ∑ k : Fin (n + 1), γ (ij.1, k) * M k ij.2) := by
    apply MvPolynomial.algHom_ext
    intro ij
    simp [subst_X]
  have := congrArg (fun f => f p) h
  simpa [coe_aeval_eq_eval] using this

/-- The substitution as an algebra equivalence (for invertible `M`). -/
noncomputable def substEquiv (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hM : IsUnit M.det) :
    MvPolynomial (Fin (r + 1) × Fin (n + 1)) K ≃ₐ[K]
      MvPolynomial (Fin (r + 1) × Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom (subst r M) (subst r M⁻¹)
    (by rw [subst_comp, Matrix.mul_nonsing_inv _ hM, subst_one])
    (by rw [subst_comp, Matrix.nonsing_inv_mul _ hM, subst_one])

lemma substEquiv_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hM : IsUnit M.det)
    (p : MvPolynomial (Fin (r + 1) × Fin (n + 1)) K) :
    substEquiv (r := r) M hM p = subst r M p := rfl

lemma squarefree_algEquiv {A : Type*} [CommRing A] [Algebra K A] (e : A ≃ₐ[K] A) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa using this
  have hu := hx _ h1
  have := hu.map e
  simpa using this

lemma chowLeadCoeff_C_mul (c : K) (p : MvPolynomial (Fin (r + 1) × Fin (n + 1)) K) :
    chowLeadCoeff (C c * p) = c * chowLeadCoeff p := by
  unfold chowLeadCoeff
  rw [map_mul, rename_C, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C]

lemma chowLeadCoeff_ne_zero {p : MvPolynomial (Fin (r + 1) × Fin (n + 1)) K} (hp : p ≠ 0) :
    chowLeadCoeff p ≠ 0 := by
  unfold chowLeadCoeff
  rw [MonomialOrder.leadingCoeff_ne_zero_iff]
  intro h
  apply hp
  apply rename_injective _ toLex.injective
  rw [h, map_zero]

lemma mem_incidence_linImage (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hM : IsUnit M.det)
    (V : Set (ProjSpace n K)) (γ : Fin (r + 1) × Fin (n + 1) → K) :
    γ ∈ chowIncidence (linImage M V) r ↔
      (fun ij : Fin (r + 1) × Fin (n + 1) => ∑ k : Fin (n + 1), γ (ij.1, k) * M k ij.2) ∈
        chowIncidence V r := by
  have key : ∀ (x : Fin (n + 1) → K) (i : Fin (r + 1)),
      ∑ j : Fin (n + 1), (∑ k : Fin (n + 1), γ (i, k) * M k j) * x j =
        ∑ k : Fin (n + 1), γ (i, k) * M.mulVec x k := by
    intro x i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  constructor
  · rintro ⟨y, ⟨x, hxV, hyx⟩, hy⟩
    refine ⟨x, hxV, fun i => ?_⟩
    rw [key x.1 i, ← hyx]
    exact hy i
  · rintro ⟨x, hxV, hx⟩
    have hne : M.mulVec x.1 ≠ 0 := by
      intro h
      apply x.2
      have := congrArg (fun v => M⁻¹.mulVec v) h
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM] using this
    refine ⟨⟨M.mulVec x.1, hne⟩, ⟨x, hxV, rfl⟩, fun i => ?_⟩
    rw [← key x.1 i]
    exact hx i

end P2M_30d179c6

open P2M_30d179c6 in
theorem solution {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hM : IsUnit M.det)
    (V : Set (ProjSpace n K)) (hV : IsProjVariety V) (hVeq : IsProjEquidim V r)
    (C : MvPolynomial (Fin (r + 1) × Fin (n + 1)) K) (hC : IsNormalizedChowForm V r C) :
    IsNormalizedChowForm (linImage M V) r
      (MvPolynomial.C (chowLeadCoeff (MvPolynomial.aeval (fun ij : Fin (r + 1) × Fin (n + 1) =>
          ∑ k : Fin (n + 1), MvPolynomial.X (ij.1, k) * MvPolynomial.C (M k ij.2)) C))⁻¹ *
        MvPolynomial.aeval (fun ij : Fin (r + 1) × Fin (n + 1) =>
          ∑ k : Fin (n + 1), MvPolynomial.X (ij.1, k) * MvPolynomial.C (M k ij.2)) C) := by
  obtain ⟨⟨hC0, hCsq, hCzero⟩, -⟩ := hC
  have hC₁e : MvPolynomial.aeval (fun ij : Fin (r + 1) × Fin (n + 1) =>
          ∑ k : Fin (n + 1), MvPolynomial.X (ij.1, k) * MvPolynomial.C (M k ij.2)) C =
      substEquiv (r := r) M hM C := rfl
  rw [hC₁e]
  set C₁ := substEquiv (r := r) M hM C with hC₁def
  have hC₁0 : C₁ ≠ 0 := by
    intro h
    apply hC0
    apply (substEquiv (r := r) M hM).injective
    rw [← hC₁def, h, map_zero]
  have hlc : chowLeadCoeff C₁ ≠ 0 := chowLeadCoeff_ne_zero hC₁0
  have hu : IsUnit (MvPolynomial.C (chowLeadCoeff C₁)⁻¹ :
      MvPolynomial (Fin (r + 1) × Fin (n + 1)) K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc)).map MvPolynomial.C
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact mul_ne_zero hu.ne_zero hC₁0
  · have hsq : Squarefree C₁ := squarefree_algEquiv _ hCsq
    have hass : Associated C₁ (MvPolynomial.C (chowLeadCoeff C₁)⁻¹ * C₁) :=
      ⟨hu.unit, by rw [mul_comm]; rfl⟩
    exact hass.squarefree_iff.mp hsq
  · intro γ
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, mul_eq_zero,
      or_iff_right (inv_ne_zero hlc), hC₁def, substEquiv_apply, eval_subst, hCzero,
      mem_incidence_linImage M hM]
  · rw [chowLeadCoeff_C_mul, inv_mul_cancel₀ hlc]
