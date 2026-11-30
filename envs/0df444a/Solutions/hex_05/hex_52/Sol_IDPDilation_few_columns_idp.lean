-- Prove2me | solution 1 for IDPDilation.few_columns_idp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:51.599045+00:00
-- url     : https://prove2.me/submissions/fe256f26-d3c4-4206-abb7-0ac7639e1418

import Mathlib
import Theorems.hex_64.hex_b0.Thm_IDPDilation_lemma_8

open FourBlockIP.FPT

namespace IDPDilation.FCAux

/-- the rank bound: a linearly independent set of rows of a matrix with nonzero columns in `J`
has at most `|J|` elements. -/
theorem card_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (s : Set (Fin m))
    (hs : LinearIndepOn ℝ (fun i j => (A i j : ℝ)) s) :
    s.ncard ≤ (Finset.univ.filter (fun j => ∃ i, A i j ≠ 0)).card := by
  classical
  set J := Finset.univ.filter (fun j => ∃ i, A i j ≠ 0)
  let w : Fin m → (J → ℝ) := fun i j => (A i j.1 : ℝ)
  let g : (J → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u j => if h : j ∈ J then u ⟨j, h⟩ else 0
      map_add' := by intro u u'; funext j; by_cases h : j ∈ J <;> simp [h]
      map_smul' := by intro c u; funext j; by_cases h : j ∈ J <;> simp [h] }
  have hv : (fun i j => (A i j : ℝ)) = fun i => g (w i) := by
    funext i j
    by_cases h : j ∈ J
    · simp [g, w, h]
    · have : A i j = 0 := by
        by_contra hne; exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hne⟩)
      simp [g, w, h, this]
  have hw : LinearIndepOn ℝ w s := by
    rw [hv] at hs
    exact LinearIndependent.of_comp g hs
  have := LinearIndependent.fintype_card_le_finrank (R := ℝ) (M := J → ℝ)
    (b := fun x : s => w x) hw
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simpa [Module.finrank_fintype_fun_eq_card] using this

end IDPDilation.FCAux

open IDPDilation.FCAux in
theorem solution (d Δ : ℕ) :
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      (Finset.univ.filter (fun j => ∃ i, S.2.2 i j ≠ 0)).card ≤ d}
      ((2 * (4 * d + 1) * max Δ 1 + 1) ^ d *
        (Finset.Icc 1 ((2 * (4 * d + 1) * max Δ 1 + 1) ^ d)).lcm id) := by
  classical
  have L8 := (IDPDilation.lemma_8 d Δ).2.2
  intro m n A hA b
  obtain ⟨hΔ, hcard⟩ := hA
  set Q : Set (Fin n → ℝ) := {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b} with hQ
  by_cases hne : Q.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    intro k x hx
    simp at hx
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨s, hsli, hsmax⟩ := exists_maximal_linearIndepOn ℝ (fun i j => (A i j : ℝ))
  set F := (Set.toFinite s).toFinset
  have hp : F.card ≤ d := by
    rw [← Set.ncard_eq_toFinset_card]; exact (card_le A s hsli).trans hcard
  set p := F.card
  let e : Fin p ≃ F := F.equivFin.symm
  let A' : Matrix (Fin d) (Fin n) ℤ := fun i j => if h : i.1 < p then A (e ⟨i.1, h⟩).1 j else 0
  let b' : Fin d → ℤ := fun i => if h : i.1 < p then b (e ⟨i.1, h⟩).1 else 0
  have hA' : ⟨d, n, A'⟩ ∈ {S : SizedMatrix | S.1 = d ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)} := by
    refine ⟨rfl, fun i j => ?_⟩
    show |A' i j| ≤ _
    simp only [A']
    split_ifs
    · exact hΔ _ _
    · simp
  have key := L8 d n A' hA' b'
  -- the two polyhedra coincide
  have hQQ : {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A' i j : ℝ) * x j) = castVec b'} = Q := by
    ext x
    simp only [hQ, Set.mem_ofPred_eq]
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro hx
      -- rows in s
      have hs : ∀ t ∈ s, ∑ j, (A t j : ℝ) * x j = (b t : ℝ) := by
        intro t ht
        have htF : t ∈ F := (Set.toFinite s).mem_toFinset.2 ht
        set i0 := e.symm ⟨t, htF⟩
        have hi0 : (i0 : ℕ) < d := lt_of_lt_of_le i0.2 hp
        have := congrFun hx ⟨i0, hi0⟩
        have he : e ⟨(i0 : ℕ), i0.2⟩ = ⟨t, htF⟩ := by simp [i0]
        simp only [A', b', castVec, i0.2, dif_pos] at this
        rw [he] at this
        exact this
      funext i
      let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v => ∑ j, v j * (x j - x0 j)
          map_add' := by intro u v; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := by intro c u; simp [Finset.mul_sum, mul_assoc] }
      have hx0s : ∀ t, ∑ j, (A t j : ℝ) * x0 j = (b t : ℝ) := fun t => congrFun hx0.2 t
      have hspan : Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' s) ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [mul_sub, Finset.sum_sub_distrib, hs t ht, hx0s t, sub_self]
      have hmem : (fun j => (A i j : ℝ)) ∈ Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' s) := by
        by_cases hi : i ∈ s
        · exact Submodule.subset_span ⟨i, hi, rfl⟩
        · obtain ⟨a, ha, hav⟩ := hsmax i hi
          have := Submodule.smul_mem _ a⁻¹ hav
          rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
      have h0 := hspan hmem
      simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, mul_sub,
        Finset.sum_sub_distrib, sub_eq_zero] at h0
      show ∑ j, (A i j : ℝ) * x j = (b i : ℝ)
      rw [h0, hx0s i]
    · intro hx
      funext i
      have hxi : ∀ t, ∑ j, (A t j : ℝ) * x j = (b t : ℝ) := fun t => congrFun hx t
      show ∑ j, (A' i j : ℝ) * x j = (b' i : ℝ)
      simp only [A', b']
      split_ifs
      · exact hxi _
      · simp
  rw [← hQQ]
  exact key
