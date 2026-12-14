-- Prove2me | solution 1 for PartialHomog.Threshold.corollary_E_14_extraction
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:38:45.928354+00:00
-- url     : https://prove2.me/submissions/dda1aaf6-7b37-4193-b6eb-f1e8f796a3d8

import Mathlib
import Definitions.hex_dd.hex_96.Def_PartialHomog_Threshold_Components
import Definitions.hex_4b.hex_1d.Def_PartialHomog_Threshold_Circuit
import Definitions.hex_49.hex_8e.Def_PartialHomog_Threshold_ProductGates
import Definitions.hex_37.hex_42.Def_PartialHomog_Threshold_Complexity

open MvPolynomial

open PartialHomog.Threshold

namespace P2M_24948c32

variable {R : Type*} [CommRing R] {N K : ℕ}

lemma value_var (Φ : Circuit R N K) (v : Fin Φ.size) (a : Fin N) (h : Φ.gate v = .var a) :
    Φ.value v = X a := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_const (Φ : Circuit R N K) (v : Fin Φ.size) (c : R) (h : Φ.gate v = .const c) :
    Φ.value v = C c := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_sum (Φ : Circuit R N K) (v : Fin Φ.size) (terms : List (R × Fin v.val))
    (h : Φ.gate v = .sum terms) :
    Φ.value v = (terms.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩).sum := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

lemma value_prod (Φ : Circuit R N K) (v : Fin Φ.size) (args : List (Fin v.val))
    (hargs : 2 ≤ args.length) (h : Φ.gate v = .prod args hargs) :
    Φ.value v = (args.map fun u => Φ.value ⟨u.val, lt_trans u.isLt v.isLt⟩).prod := by
  obtain ⟨t, ht⟩ := v
  rw [Circuit.value.eq_1]
  rw [h]

omit [CommRing R] in
lemma prodInputs_of_prod (Φ : Circuit R N K) (v : Fin Φ.size) (args : List (Fin v.val))
    (hargs : 2 ≤ args.length) (h : Φ.gate v = .prod args hargs) :
    Φ.prodInputs v = args.map fun u => ⟨u.val, lt_trans u.isLt v.isLt⟩ := by
  unfold Circuit.prodInputs
  rw [h]
  rfl

omit [CommRing R] in
lemma exists_prod_of_isProdGate (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) :
    ∃ args : List (Fin v.val), ∃ hargs : 2 ≤ args.length, Φ.gate v = .prod args hargs := by
  unfold Circuit.IsProdGate at hv
  revert hv
  rcases Φ.gate v with a | c | terms | ⟨args, hargs⟩
  · simp [Gate.isProd]
  · simp [Gate.isProd]
  · simp [Gate.isProd]
  · intro _; exact ⟨args, hargs, rfl⟩

lemma value_prod_eq (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v) :
    Φ.value v = ∏ k : Fin (Φ.prodInputs v).length, Φ.value (Φ.prodInputs v)[k] := by
  obtain ⟨args, hargs, hg⟩ := exists_prod_of_isProdGate Φ v hv
  show Φ.value v = ∏ k : Fin (Φ.prodInputs v).length, Φ.value (Φ.prodInputs v)[k.val]
  rw [Fin.prod_univ_fun_getElem (Φ.prodInputs v) Φ.value]
  rw [value_prod Φ v args hargs hg, prodInputs_of_prod Φ v args hargs hg, List.map_map]
  rfl

lemma isConstPoly_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin N) R)
    (h : ∀ i ∈ s, IsConstPoly (f i)) : IsConstPoly (∏ i ∈ s, f i) := by
  refine Finset.prod_induction f IsConstPoly ?_ ?_ h
  · rintro a b ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c * d, by rw [C_mul]⟩
  · exact ⟨1, by rw [C_1]⟩

/-- generic induction over the gates for a linear map `F` and a submodule `S`. -/
lemma map_value_mem (Φ : Circuit R N K)
    (F : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R)
    (S : Submodule R (MvPolynomial (Fin N) R))
    (hvar : ∀ a, F (X a) ∈ S) (hconst : ∀ c, F (C c) ∈ S)
    (hprod : ∀ v, Φ.IsProdGate v → F (Φ.value v) ∈ S) : ∀ v, F (Φ.value v) ∈ S := by
  intro ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases hΦ : Φ.gate ⟨n, hn⟩ with a | c | terms | ⟨args, hargs⟩
    · rw [value_var _ _ a hΦ]; exact hvar a
    · rw [value_const _ _ c hΦ]; exact hconst c
    · rw [value_sum Φ ⟨n, hn⟩ terms hΦ, map_list_sum, List.map_map]
      apply list_sum_mem
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, _, rfl⟩ := hx
      simp only [Function.comp_apply, map_smul]
      exact S.smul_mem _ (ih _ e.2.isLt _)
    · apply hprod
      unfold Circuit.IsProdGate
      rw [hΦ]
      rfl

lemma hcomp_eq_self {p : MvPolynomial (Fin N) R} {n : ℕ} (h : p.IsHomogeneous n) :
    homogeneousComponent n p = p := by
  rw [homogeneousComponent_of_mem (mem_homogeneousSubmodule n p |>.mpr h), if_pos rfl]

lemma hcomp_eq_zero {p : MvPolynomial (Fin N) R} {m n : ℕ} (h : p.IsHomogeneous n)
    (hmn : m ≠ n) : homogeneousComponent m p = 0 := by
  rw [homogeneousComponent_of_mem (mem_homogeneousSubmodule n p |>.mpr h), if_neg hmn]

lemma affine_decomp {a : MvPolynomial (Fin N) R} (ha : IsAffine a) :
    a = C (coeff 0 a) + homogeneousComponent 1 a := by
  ext d
  rw [coeff_add, coeff_C, coeff_homogeneousComponent]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · rw [if_neg (Ne.symm hd0), zero_add]
    by_cases hd1 : d.degree = 1
    · rw [if_pos hd1]
    · rw [if_neg hd1]
      apply coeff_eq_zero_of_totalDegree_lt
      have hdeg : d.degree ≠ 0 := by
        intro h
        apply hd0
        rwa [Finsupp.degree_eq_zero_iff] at h
      have : 2 ≤ d.degree := by omega
      unfold IsAffine at ha
      show a.totalDegree < d.degree
      omega

lemma isLinearForm_C_mul (c : R) {a : MvPolynomial (Fin N) R} :
    IsLinearForm (C c * homogeneousComponent 1 a) := by
  have := (isHomogeneous_C (Fin N) c).mul (homogeneousComponent_isHomogeneous 1 a)
  rwa [zero_add] at this

lemma hc2_affine_mul {a b : MvPolynomial (Fin N) R} (ha : IsAffine a) (hb : IsAffine b) (c : R) :
    homogeneousComponent 2 (a * (b * C c)) =
      (C c * homogeneousComponent 1 a) * homogeneousComponent 1 b := by
  have hA := affine_decomp ha
  have hB := affine_decomp hb
  have h1a' := homogeneousComponent_isHomogeneous 1 a
  have h1b' := homogeneousComponent_isHomogeneous 1 b
  generalize coeff 0 a = a0 at hA
  generalize coeff 0 b = b0 at hB
  generalize homogeneousComponent 1 a = a1 at hA h1a' ⊢
  generalize homogeneousComponent 1 b = b1 at hB h1b' ⊢
  have hexp : a * (b * C c) = C (a0 * b0 * c) + C (a0 * c) * b1 +
      C (b0 * c) * a1 + (C c * a1) * b1 := by
    rw [hA, hB]
    simp only [map_mul]
    ring
  have hT1 : (C (a0 * b0 * c) : MvPolynomial (Fin N) R).IsHomogeneous 0 :=
    isHomogeneous_C _ _
  have hT2 : (C (a0 * c) * b1).IsHomogeneous 1 := by
    have := (isHomogeneous_C (Fin N) (a0 * c)).mul h1b'
    rwa [zero_add] at this
  have hT3 : (C (b0 * c) * a1).IsHomogeneous 1 := by
    have := (isHomogeneous_C (Fin N) (b0 * c)).mul h1a'
    rwa [zero_add] at this
  have hT4 : ((C c * a1) * b1).IsHomogeneous 2 := by
    have := ((isHomogeneous_C (Fin N) c).mul h1a').mul h1b'
    simpa using this
  rw [hexp, map_add, map_add, map_add, hcomp_eq_zero hT1 (by norm_num),
    hcomp_eq_zero hT2 (by norm_num), hcomp_eq_zero hT3 (by norm_num), hcomp_eq_self hT4]
  simp

lemma hc2_prod_gate (Φ : Circuit R N K) (v : Fin Φ.size) (hv : Φ.IsProdGate v)
    (h2 : Φ.MultipliesTwoAffine v) :
    ∃ ℓ m : MvPolynomial (Fin N) R, IsLinearForm ℓ ∧ IsLinearForm m ∧
      homogeneousComponent 2 (Φ.value v) = ℓ * m := by
  classical
  obtain ⟨i, j, hij, _, _, hai, haj, hrest⟩ := h2
  obtain ⟨c, hc⟩ := isConstPoly_prod ((Finset.univ.erase i).erase j)
    (fun l => Φ.value (Φ.prodInputs v)[l])
    (fun l hl => hrest l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
      (Finset.ne_of_mem_erase hl))
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hval : Φ.value v = Φ.value (Φ.prodInputs v)[i] * (Φ.value (Φ.prodInputs v)[j] * C c) := by
    rw [value_prod_eq Φ v hv, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hjmem, hc]
  refine ⟨C c * homogeneousComponent 1 (Φ.value (Φ.prodInputs v)[i]),
    homogeneousComponent 1 (Φ.value (Φ.prodInputs v)[j]), isLinearForm_C_mul c,
    homogeneousComponent_isHomogeneous 1 _, ?_⟩
  rw [hval, hc2_affine_mul hai haj c]

end P2M_24948c32

open P2M_24948c32 in
theorem solution {R : Type*} [CommRing R] {N K : ℕ}
    (ϕ : Fin K → MvPolynomial (Fin N) R) (hquad : IsQuadraticMap ϕ)
    (Φ : Circuit R N K) (hΦ : Φ.Computes ϕ)
    (htwo : ∀ v, Φ.IsProdGate v → Φ.MultipliesTwoAffine v) :
    HasQuadAlg ϕ Φ.numProd := by
  classical
  have key : ∀ v : Fin Φ.size, ∃ ℓ m : MvPolynomial (Fin N) R, IsLinearForm ℓ ∧ IsLinearForm m ∧
      (Φ.IsProdGate v → homogeneousComponent 2 (Φ.value v) = ℓ * m) := by
    intro v
    by_cases hv : Φ.IsProdGate v
    · obtain ⟨ℓ, m, hℓ, hm, h⟩ := hc2_prod_gate Φ v hv (htwo v hv)
      exact ⟨ℓ, m, hℓ, hm, fun _ => h⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h => absurd h hv⟩
  choose ℓ' m' hℓ' hm' hprod' using key
  let e : Fin Φ.prodGates.card ≃ Φ.prodGates := Φ.prodGates.equivFin.symm
  refine ⟨fun i => ℓ' (e i), fun i => m' (e i), fun i => hℓ' _, fun i => hm' _, ?_⟩
  intro s
  set S : Submodule R (MvPolynomial (Fin N) R) := Submodule.span R
    ((fun v => homogeneousComponent 2 (Φ.value v)) '' (Φ.prodGates : Set (Fin Φ.size))) with hS
  have hmem : homogeneousComponent 2 (Φ.value (Φ.out s)) ∈ S := by
    refine map_value_mem Φ (homogeneousComponent 2) S ?_ ?_ ?_ (Φ.out s)
    · intro a
      rw [hcomp_eq_zero (isHomogeneous_X R a) (by norm_num)]
      exact S.zero_mem
    · intro c
      rw [hcomp_eq_zero (isHomogeneous_C (Fin N) c) (by norm_num)]
      exact S.zero_mem
    · intro v hv
      apply Submodule.subset_span
      exact ⟨v, by simpa [Circuit.prodGates] using hv, rfl⟩
  rw [hΦ s, hcomp_eq_self (hquad s)] at hmem
  refine (Submodule.span_le.mpr ?_) hmem
  rintro _ ⟨v, hv, rfl⟩
  have hv' : Φ.IsProdGate v := by simpa [Circuit.prodGates] using hv
  apply Submodule.subset_span
  refine ⟨e.symm ⟨v, hv⟩, ?_⟩
  simp only [Equiv.apply_symm_apply]
  exact (hprod' v hv').symm

