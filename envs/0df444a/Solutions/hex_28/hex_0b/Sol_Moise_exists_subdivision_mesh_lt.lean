-- Prove2me | solution 1 for Moise.exists_subdivision_mesh_lt
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T19:21:31.957997+00:00
-- url     : https://prove2.me/submissions/73242bb6-9d31-43f6-9780-85f1121c0fce

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

open Moise

private lemma eq_of_centroid_mem_face {n : ℕ} (τ ρ : Simplex n)
    (hface : ρ.IsFace τ)
    (hmem : τ.vertices.centroid ℝ id ∈ ρ.carrier) :
    ρ.vertices = τ.vertices := by
  classical
  have hconv := (Finset.mem_convexHull' (R := ℝ) (s := ρ.vertices)
    (x := τ.vertices.centroid ℝ id)).mp hmem
  rcases hconv with ⟨w, _, hw_sum, hw_pt⟩
  have hcard_pos : (0 : ℝ) < (τ.vertices.card : ℝ) :=
    Nat.cast_pos.mpr τ.nonempty.card_pos
  have hcard_ne : (τ.vertices.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hcent : τ.vertices.centroid ℝ id =
      ∑ y ∈ τ.vertices, (τ.vertices.card : ℝ)⁻¹ • y := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination]
    · rfl
    · simp [Finset.centroidWeights, mul_inv_cancel₀ hcard_ne]
  let w' : τ.vertices → ℝ := fun y =>
    (if y.1 ∈ ρ.vertices then w y.1 else 0) - (τ.vertices.card : ℝ)⁻¹
  have hw'_sum : ∑ y : τ.vertices, w' y = 0 := by
    simp only [w', Finset.sum_sub_distrib]
    have h1 : (∑ y : τ.vertices, if y.1 ∈ ρ.vertices then w y.1 else 0) =
        ∑ y ∈ ρ.vertices, w y := by
      have hcoe : (∑ y : τ.vertices, if y.1 ∈ ρ.vertices then w y.1 else 0) =
          ∑ y ∈ τ.vertices, if y ∈ ρ.vertices then w y else 0 :=
        Finset.sum_coe_sort τ.vertices (fun y => if y ∈ ρ.vertices then w y else 0)
      rw [hcoe, ← Finset.sum_filter (p := fun y => y ∈ ρ.vertices)]
      congr 1
      ext y
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hy => hface hy
    have h2 : (∑ _y : τ.vertices, (τ.vertices.card : ℝ)⁻¹) = 1 := by
      simp [Finset.sum_const, mul_inv_cancel₀ hcard_ne]
    rw [h1, hw_sum, h2, sub_self]
  have hw'_pt : ∑ y : τ.vertices, w' y • (y : EuclideanSpace ℝ (Fin n)) = 0 := by
    simp only [w', sub_smul, Finset.sum_sub_distrib]
    have h1 : (∑ y : τ.vertices,
        (if y.1 ∈ ρ.vertices then w y.1 else 0) • (y : EuclideanSpace ℝ (Fin n))) =
        ∑ y ∈ ρ.vertices, w y • y := by
      have hcoe : (∑ y : τ.vertices,
          (if y.1 ∈ ρ.vertices then w y.1 else 0) • (y : EuclideanSpace ℝ (Fin n))) =
          ∑ y ∈ τ.vertices, (if y ∈ ρ.vertices then w y else 0) • y :=
        Finset.sum_coe_sort τ.vertices (fun y => (if y ∈ ρ.vertices then w y else 0) • y)
      rw [hcoe]
      have : ∑ y ∈ τ.vertices, (if y ∈ ρ.vertices then w y else 0) • y =
          ∑ y ∈ τ.vertices.filter (· ∈ ρ.vertices), w y • y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [this]
      congr 1
      ext y
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hy => hface hy
    have h2 : (∑ y : τ.vertices, (τ.vertices.card : ℝ)⁻¹ • (y : EuclideanSpace ℝ (Fin n))) =
        τ.vertices.centroid ℝ id := by
      rw [hcent]
      exact Finset.sum_coe_sort τ.vertices (fun y => (τ.vertices.card : ℝ)⁻¹ • y)
    rw [h1, hw_pt, h2, sub_self]
  have hw'_zero : ∀ y : τ.vertices, w' y = 0 := fun y =>
    τ.affineIndep.eq_zero_of_sum_eq_zero hw'_sum hw'_pt y (Finset.mem_univ y)
  refine Finset.Subset.antisymm hface ?_
  intro y hy
  have hy0 := hw'_zero ⟨y, hy⟩
  dsimp [w'] at hy0
  by_contra hy_not
  simp only [hy_not, ↓reduceIte, zero_sub, neg_eq_zero] at hy0
  exact hcard_ne (inv_eq_zero.mp hy0)

private lemma simplex_eq_of_vertices_eq {n : ℕ} {σ₁ σ₂ : Simplex n}
    (h : σ₁.vertices = σ₂.vertices) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; simp_all

private noncomputable def barycenter {n : ℕ} (σ : Simplex n) : EuclideanSpace ℝ (Fin n) :=
  σ.vertices.centroid ℝ id

private lemma barycenter_def' {n : ℕ} (σ : Simplex n) :
    barycenter σ = ∑ v ∈ σ.vertices, (σ.vertices.card : ℝ)⁻¹ • v := by
  unfold barycenter
  have hne : (σ.vertices.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr σ.nonempty.card_pos.ne'
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination]
  · rfl
  · simp [Finset.centroidWeights, mul_inv_cancel₀ hne]

private lemma barycenter_mem_carrier {n : ℕ} (σ : Simplex n) :
    barycenter σ ∈ σ.carrier :=
  Finset.centroid_mem_convexHull σ.vertices σ.nonempty

private lemma barycenter_injOn {n : ℕ} (K : EuclideanComplex n) :
    Set.InjOn (barycenter (n := n)) K.simplices := by
  intro σ₁ hσ₁ σ₂ hσ₂ hb
  have h1 : barycenter σ₁ ∈ σ₁.carrier := barycenter_mem_carrier σ₁
  have h2 : barycenter σ₁ ∈ σ₂.carrier := hb ▸ barycenter_mem_carrier σ₂
  obtain ⟨ρ, _, hρ₁, hρ₂, hρ_car⟩ := K.inter_face hσ₁ hσ₂ ⟨barycenter σ₁, h1, h2⟩
  have hb_ρ : barycenter σ₁ ∈ ρ.carrier := hρ_car ▸ ⟨h1, h2⟩
  have hb_ρ₂ : barycenter σ₂ ∈ ρ.carrier := hb ▸ hb_ρ
  have hρ₁_eq := eq_of_centroid_mem_face σ₁ ρ hρ₁ hb_ρ
  have hρ₂_eq := eq_of_centroid_mem_face σ₂ ρ hρ₂ hb_ρ₂
  exact simplex_eq_of_vertices_eq (hρ₁_eq.symm.trans hρ₂_eq)

private def FaceChain {n : ℕ} (K : EuclideanComplex n) (C : Finset (Simplex n)) : Prop :=
  C.Nonempty ∧ (∀ σ ∈ C, σ ∈ K.simplices) ∧
    (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.IsFace σ₂ ∨ σ₂.IsFace σ₁)

private lemma faceChain_subset {n : ℕ} {K : EuclideanComplex n} {C C' : Finset (Simplex n)}
    (hC : FaceChain K C) (hsub : C' ⊆ C) (hne : C'.Nonempty) :
    FaceChain K C' :=
  ⟨hne, fun σ hσ => hC.2.1 σ (hsub hσ),
   fun σ₁ h₁ σ₂ h₂ => hC.2.2 σ₁ (hsub h₁) σ₂ (hsub h₂)⟩

private lemma faceChain_exists_max {n : ℕ} {K : EuclideanComplex n} {C : Finset (Simplex n)}
    (hC : FaceChain K C) :
    ∃ σ_max ∈ C, ∀ σ ∈ C, σ.IsFace σ_max := by
  obtain ⟨σ_max, hσ_max, hmax⟩ := Finset.exists_max_image C (fun σ => σ.vertices.card) hC.1
  refine ⟨σ_max, hσ_max, fun σ hσ => ?_⟩
  rcases hC.2.2 σ hσ σ_max hσ_max with h | h
  · exact h
  · have hcard := hmax σ hσ
    have heq := Finset.eq_of_subset_of_card_le h hcard
    rw [Simplex.IsFace, heq]

private lemma sum_barycenter_eq_sum_vertices {n : ℕ} {C : Finset (Simplex n)}
    {σ_max : Simplex n} (hsub : ∀ σ ∈ C, σ.IsFace σ_max) (w : Simplex n → ℝ) :
    ∑ σ ∈ C, w σ • barycenter σ =
      ∑ v ∈ σ_max.vertices,
        (∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) • v := by
  simp_rw [barycenter_def', Finset.smul_sum, smul_smul]
  have h1 : ∑ σ ∈ C, ∑ v ∈ σ.vertices, (w σ * (σ.vertices.card : ℝ)⁻¹) • v =
      ∑ σ ∈ C, ∑ v ∈ σ_max.vertices,
        (if v ∈ σ.vertices then w σ * (σ.vertices.card : ℝ)⁻¹ else 0) • v := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hf : σ_max.vertices.filter (fun v => v ∈ σ.vertices) = σ.vertices := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv => hsub σ hσ hv
    conv_lhs =>
      arg 1
      rw [← hf]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ σ.vertices <;> simp [hv]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [ite_smul, zero_smul]
  rw [← Finset.sum_filter, Finset.sum_smul]

private lemma faceChain_affineIndep {n : ℕ} {K : EuclideanComplex n} {C : Finset (Simplex n)}
    (hC : FaceChain K C) :
    AffineIndependent ℝ (fun v : C.image barycenter => (v : EuclideanSpace ℝ (Fin n))) := by
  classical
  have hinj := (barycenter_injOn K).mono (fun σ hσ => hC.2.1 σ hσ)
  let σ₀ := hC.1.choose
  have hσ₀ : σ₀ ∈ C := hC.1.choose_spec
  let b₀ : C.image barycenter := ⟨barycenter σ₀, Finset.mem_image_of_mem _ hσ₀⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ b₀]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let w : Simplex n → ℝ := fun σ =>
    if h : σ ∈ C then
      if hne : (⟨barycenter σ, Finset.mem_image_of_mem _ h⟩ : C.image barycenter) = b₀ then
        - ∑ j : {j : C.image barycenter // j ≠ b₀}, g j
      else
        g ⟨⟨barycenter σ, Finset.mem_image_of_mem _ h⟩, hne⟩
    else 0
  have hw_sum : ∑ σ ∈ C, w σ = 0 := by
    have hsum_img : ∑ b : C.image barycenter,
        (if hne : b = b₀ then
          - ∑ j : {j : C.image barycenter // j ≠ b₀}, g j
        else g ⟨b, hne⟩) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)]
      simp only [↓reduceDIte]
      have hrest : ∑ x ∈ Finset.univ.erase b₀,
          (if hne : x = b₀ then
            - ∑ j : {j : C.image barycenter // j ≠ b₀}, g j
          else g ⟨x, hne⟩) =
          ∑ j : {j : C.image barycenter // j ≠ b₀}, g j := by
        refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ h
          exact congrArg Subtype.val h
        · intro j _
          exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
        · intro x hx
          have hne : x ≠ b₀ := (Finset.mem_erase.mp hx).1
          simp [hne]
      rw [hrest, neg_add_cancel]
    rw [← hsum_img]
    refine Finset.sum_bij (fun (σ : Simplex n) (hσ : σ ∈ C) =>
        (⟨barycenter σ, Finset.mem_image_of_mem _ hσ⟩ : C.image barycenter))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro σ₁ h₁ σ₂ h₂ heq
      exact hinj h₁ h₂ (congrArg Subtype.val heq)
    · intro b _
      rcases Finset.mem_image.mp b.2 with ⟨σ, hσ, hbeq⟩
      exact ⟨σ, hσ, Subtype.ext hbeq⟩
    · intro σ hσ
      simp [w, hσ]
  have hw_pt : ∑ σ ∈ C, w σ • barycenter σ = 0 := by
    have h1 : ∑ j : {j : C.image barycenter // j ≠ b₀},
        g j • (j.1.1 - b₀.1) = 0 := by
      simpa [vsub_eq_sub] using hg
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h1
    have h2 : ∑ σ ∈ C, w σ • barycenter σ =
        (∑ j : {j : C.image barycenter // j ≠ b₀}, g j • j.1.1) -
        (∑ j : {j : C.image barycenter // j ≠ b₀}, g j) • b₀.1 := by
      have hbij : ∑ σ ∈ C, w σ • barycenter σ =
          ∑ b : C.image barycenter,
            (if hne : b = b₀ then
              - ∑ j : {j : C.image barycenter // j ≠ b₀}, g j
            else g ⟨b, hne⟩) • b.1 := by
        refine Finset.sum_bij (fun (σ : Simplex n) (hσ : σ ∈ C) =>
            (⟨barycenter σ, Finset.mem_image_of_mem _ hσ⟩ : C.image barycenter))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro σ₁ h₁ σ₂ h₂ heq
          exact hinj h₁ h₂ (congrArg Subtype.val heq)
        · intro b _
          rcases Finset.mem_image.mp b.2 with ⟨σ, hσ, hbeq⟩
          exact ⟨σ, hσ, Subtype.ext hbeq⟩
        · intro σ hσ
          simp [w, hσ]
      rw [hbij, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)]
      simp only [↓reduceDIte, neg_smul]
      have hrest : ∑ x ∈ Finset.univ.erase b₀,
          (if hne : x = b₀ then
            - ∑ j : {j : C.image barycenter // j ≠ b₀}, g j
          else g ⟨x, hne⟩) • x.1 =
          ∑ j : {j : C.image barycenter // j ≠ b₀}, g j • j.1.1 := by
        refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ h
          exact congrArg Subtype.val h
        · intro j _
          exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
        · intro x hx
          have hne : x ≠ b₀ := (Finset.mem_erase.mp hx).1
          simp [hne]
      rw [hrest, add_comm, sub_eq_add_neg]
    rw [h2, h1]
  have hw_zero : ∀ σ ∈ C, w σ = 0 := by
    let S := C.filter (fun σ => w σ ≠ 0)
    by_contra hne_all
    push Not at hne_all
    have hS_ne : S.Nonempty := by
      rcases hne_all with ⟨σ, hσ, hwσ⟩
      exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hwσ⟩⟩
    have hS_chain : FaceChain K S := faceChain_subset hC (Finset.filter_subset _ _) hS_ne
    obtain ⟨σ_max, hσ_max_S, hmax⟩ := faceChain_exists_max hS_chain
    have hw_max_ne : w σ_max ≠ 0 := (Finset.mem_filter.mp hσ_max_S).2
    have hS_sum : ∑ σ ∈ S, w σ = 0 := by
      rw [← hw_sum]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      split_ifs with h
      · rfl
      · exact not_not.mp h
    have hS_pt : ∑ σ ∈ S, w σ • barycenter σ = 0 := by
      rw [← hw_pt]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs with h
      · rfl
      · simp [not_not.mp h]
    have hS'_ne : (S.erase σ_max).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have hS_eq : S = {σ_max} := by
        ext σ
        simp only [Finset.mem_singleton]
        constructor
        · intro hσ
          by_contra hne
          have : σ ∈ S.erase σ_max := Finset.mem_erase.mpr ⟨hne, hσ⟩
          rw [h_empty] at this
          exact Finset.notMem_empty _ this
        · rintro rfl
          exact hσ_max_S
      rw [hS_eq, Finset.sum_singleton] at hS_sum
      exact hw_max_ne hS_sum
    have hS'_chain : FaceChain K (S.erase σ_max) :=
      faceChain_subset hS_chain (Finset.erase_subset _ _) hS'_ne
    obtain ⟨σ_prev, hσ_prev_mem, hprev_max⟩ := faceChain_exists_max hS'_chain
    have hσ_prev_ne : σ_prev ≠ σ_max := (Finset.mem_erase.mp hσ_prev_mem).1
    have hσ_prev_face : σ_prev.IsFace σ_max := hmax σ_prev (Finset.erase_subset _ _ hσ_prev_mem)
    have hv_ex : ∃ v ∈ σ_max.vertices, v ∉ σ_prev.vertices := by
      by_contra h_all
      push Not at h_all
      have heq := Finset.Subset.antisymm hσ_prev_face h_all
      exact hσ_prev_ne (simplex_eq_of_vertices_eq heq)
    rcases hv_ex with ⟨v, hv_max, hv_not_prev⟩
    rw [sum_barycenter_eq_sum_vertices hmax w] at hS_pt
    have hsum_v : ∑ u ∈ σ_max.vertices,
        (∑ σ ∈ S.filter (fun σ => u ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) = 0 := by
      have hswap : ∑ u ∈ σ_max.vertices,
          ∑ σ ∈ S.filter (fun σ => u ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹ =
          ∑ σ ∈ S, ∑ u ∈ σ_max.vertices,
            (if u ∈ σ.vertices then w σ * (σ.vertices.card : ℝ)⁻¹ else 0) := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hinner : ∀ σ ∈ S, ∑ u ∈ σ_max.vertices,
          (if u ∈ σ.vertices then w σ * (σ.vertices.card : ℝ)⁻¹ else 0) = w σ := by
        intro σ hσ
        have hf : σ_max.vertices.filter (fun u => u ∈ σ.vertices) = σ.vertices := by
          ext u
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hu => hmax σ hσ hu
        rw [← Finset.sum_filter (p := fun u => u ∈ σ.vertices), hf]
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
        have hne : (σ.vertices.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr σ.nonempty.card_pos.ne'
        rw [inv_mul_cancel₀ hne, mul_one]
      rw [Finset.sum_congr rfl hinner, hS_sum]
    have hv_coeff := σ_max.affineIndep.eq_zero_of_sum_eq_zero
      (by
        have hcoe : (∑ u : σ_max.vertices,
            (∑ σ ∈ S.filter (fun σ => u.1 ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹)) =
            ∑ u ∈ σ_max.vertices,
              (∑ σ ∈ S.filter (fun σ => u ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) :=
          Finset.sum_coe_sort σ_max.vertices
            (fun u => ∑ σ ∈ S.filter (fun σ => u ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹)
        rw [hcoe, hsum_v])
      (by
        have hcoe : (∑ u : σ_max.vertices,
            (∑ σ ∈ S.filter (fun σ => u.1 ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) •
              (u : EuclideanSpace ℝ (Fin n))) =
            ∑ u ∈ σ_max.vertices,
              (∑ σ ∈ S.filter (fun σ => u ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) • u :=
          Finset.sum_coe_sort σ_max.vertices
            (fun u => (∑ σ ∈ S.filter (fun σ => u ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) • u)
        rw [hcoe, hS_pt])
      ⟨v, hv_max⟩ (Finset.mem_univ _)
    have hfilt_eq : S.filter (fun σ => v ∈ σ.vertices) = {σ_max} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hσS, hvσ⟩
        by_contra hne
        have hσ_prev := hprev_max σ (Finset.mem_erase.mpr ⟨hne, hσS⟩)
        exact hv_not_prev (hσ_prev hvσ)
      · rintro rfl
        exact ⟨hσ_max_S, hv_max⟩
    rw [hfilt_eq, Finset.sum_singleton] at hv_coeff
    have hcard_ne : (σ_max.vertices.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr σ_max.nonempty.card_pos.ne'
    rcases mul_eq_zero.mp hv_coeff with h | h
    · exact hw_max_ne h
    · exact hcard_ne (inv_eq_zero.mp h)
  intro j
  have hj_mem : j.1.1 ∈ C.image barycenter := j.1.2
  rcases Finset.mem_image.mp hj_mem with ⟨σ, hσC, hσ_eq⟩
  have hwσ := hw_zero σ hσC
  have hne : (⟨barycenter σ, Finset.mem_image_of_mem _ hσC⟩ : C.image barycenter) ≠ b₀ := by
    intro heq
    apply j.2
    exact (Subtype.ext hσ_eq).symm.trans heq
  simp only [w, hσC, ↓reduceDIte, hne] at hwσ
  have hj_eq : (⟨⟨barycenter σ, Finset.mem_image_of_mem _ hσC⟩, hne⟩ :
      {j : C.image barycenter // j ≠ b₀}) = j := by
    ext1
    exact Subtype.ext hσ_eq
  rwa [hj_eq] at hwσ

private lemma sum_barycenter_mem_carrier {n : ℕ} {K : EuclideanComplex n} {C : Finset (Simplex n)}
    (_hC : FaceChain K C) {σ_max : Simplex n} (hmax : ∀ σ ∈ C, σ.IsFace σ_max)
    {w : Simplex n → ℝ} (hw_nonneg : ∀ σ ∈ C, 0 ≤ w σ) (hw_pos : 0 < ∑ σ ∈ C, w σ) :
    (∑ σ ∈ C, w σ)⁻¹ • (∑ σ ∈ C, w σ • barycenter σ) ∈ σ_max.carrier := by
  rw [sum_barycenter_eq_sum_vertices hmax w, Finset.smul_sum]
  unfold Simplex.carrier
  rw [Finset.mem_convexHull']
  refine ⟨fun v => (∑ σ ∈ C, w σ)⁻¹ *
      (∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹),
    ?_, ?_, ?_⟩
  · intro v _
    refine mul_nonneg (inv_nonneg.mpr hw_pos.le) (Finset.sum_nonneg fun σ hσ => ?_)
    exact mul_nonneg (hw_nonneg σ (Finset.mem_filter.mp hσ).1) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · rw [← Finset.mul_sum]
    have hswap : ∑ v ∈ σ_max.vertices,
        ∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹ =
        ∑ σ ∈ C, w σ := by
      have h1 : ∑ v ∈ σ_max.vertices,
          ∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹ =
          ∑ σ ∈ C, ∑ v ∈ σ_max.vertices,
            (if v ∈ σ.vertices then w σ * (σ.vertices.card : ℝ)⁻¹ else 0) := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hf : σ_max.vertices.filter (fun v => v ∈ σ.vertices) = σ.vertices := by
        ext v
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hv => hmax σ hσ hv
      rw [← Finset.sum_filter (p := fun v => v ∈ σ.vertices), hf]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
      have hne : (σ.vertices.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr σ.nonempty.card_pos.ne'
      rw [inv_mul_cancel₀ hne, mul_one]
    rw [hswap, inv_mul_cancel₀ hw_pos.ne']
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul]

private lemma faceChain_weights_eq {n : ℕ} {K : EuclideanComplex n} :
    ∀ (N : ℕ) (C₁ C₂ : Finset (Simplex n)),
      C₁.card + C₂.card ≤ N →
      FaceChain K C₁ → FaceChain K C₂ →
      ∀ (w₁ w₂ : Simplex n → ℝ),
        (∀ σ ∈ C₁, 0 < w₁ σ) → (∀ σ ∈ C₂, 0 < w₂ σ) →
        ∑ σ ∈ C₁, w₁ σ = ∑ σ ∈ C₂, w₂ σ →
        ∑ σ ∈ C₁, w₁ σ • barycenter σ = ∑ σ ∈ C₂, w₂ σ • barycenter σ →
        C₁ = C₂ ∧ ∀ σ ∈ C₁, w₁ σ = w₂ σ := by
  intro N
  induction N with
  | zero =>
    intro C₁ C₂ hN hC₁ _
    exfalso
    have := hC₁.1.card_pos
    omega
  | succ N ih =>
    classical
    intro C₁ C₂ hN hC₁ hC₂ w₁ w₂ hw₁ hw₂ hsum hpt
    obtain ⟨σ₁, hσ₁_mem, hmax₁⟩ := faceChain_exists_max hC₁
    obtain ⟨σ₂, hσ₂_mem, hmax₂⟩ := faceChain_exists_max hC₂
    have hM₁_pos : 0 < ∑ σ ∈ C₁, w₁ σ :=
      Finset.sum_pos (fun σ hσ => hw₁ σ hσ) hC₁.1
    have hM₂_pos : 0 < ∑ σ ∈ C₂, w₂ σ := hsum ▸ hM₁_pos
    let z := (∑ σ ∈ C₁, w₁ σ)⁻¹ • (∑ σ ∈ C₁, w₁ σ • barycenter σ)
    have hz₁ : z ∈ σ₁.carrier :=
      sum_barycenter_mem_carrier hC₁ hmax₁ (fun σ hσ => (hw₁ σ hσ).le) hM₁_pos
    have hz₂ : z ∈ σ₂.carrier := by
      dsimp [z]
      rw [hsum, hpt]
      exact sum_barycenter_mem_carrier hC₂ hmax₂ (fun σ hσ => (hw₂ σ hσ).le) hM₂_pos
    obtain ⟨ρ, _, hρ₁, hρ₂, hρ_car⟩ :=
      K.inter_face (hC₁.2.1 σ₁ hσ₁_mem) (hC₂.2.1 σ₂ hσ₂_mem) ⟨z, hz₁, hz₂⟩
    have hz_ρ : z ∈ ρ.carrier := hρ_car ▸ ⟨hz₁, hz₂⟩
    have hsub_of : ∀ (C : Finset (Simplex n)) (hC : FaceChain K C) (σ₀ : Simplex n)
        (hσ₀ : σ₀ ∈ C) (hmax : ∀ σ ∈ C, σ.IsFace σ₀) (w : Simplex n → ℝ)
        (hw : ∀ σ ∈ C, 0 < w σ) (hM : 0 < ∑ σ ∈ C, w σ)
        (hzσ : (∑ σ ∈ C, w σ)⁻¹ • (∑ σ ∈ C, w σ • barycenter σ) ∈ ρ.carrier)
        (hρσ : ρ.IsFace σ₀), σ₀.vertices ⊆ ρ.vertices := by
      intro C hC σ₀ hσ₀ hmax w hw hM hzσ hρσ
      rcases (Finset.mem_convexHull' (R := ℝ) (s := ρ.vertices)).mp hzσ with
        ⟨u, _, hu_sum, hu_pt⟩
      have h1 : (∑ σ ∈ C, w σ)⁻¹ • (∑ σ ∈ C, w σ • barycenter σ) =
          ∑ v ∈ σ₀.vertices,
            ((∑ σ ∈ C, w σ)⁻¹ *
              ∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) • v := by
        rw [sum_barycenter_eq_sum_vertices hmax w, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => by rw [smul_smul]
      let diff : σ₀.vertices → ℝ := fun v =>
        (if v.1 ∈ ρ.vertices then u v.1 else 0) -
        ((∑ σ ∈ C, w σ)⁻¹ *
          ∑ σ ∈ C.filter (fun σ => v.1 ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹)
      have hdiff_sum : ∑ v : σ₀.vertices, diff v = 0 := by
        simp only [diff, Finset.sum_sub_distrib]
        have ha : (∑ v : σ₀.vertices, if v.1 ∈ ρ.vertices then u v.1 else 0) = 1 := by
          have hcoe := Finset.sum_coe_sort σ₀.vertices
            (fun v => if v ∈ ρ.vertices then u v else 0)
          have hf : σ₀.vertices.filter (· ∈ ρ.vertices) = ρ.vertices := by
            ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv => hρσ hv
          rw [hcoe, ← Finset.sum_filter (p := (· ∈ ρ.vertices)), hf, hu_sum]
        have hb : (∑ v : σ₀.vertices,
            (∑ σ ∈ C, w σ)⁻¹ *
              ∑ σ ∈ C.filter (fun σ => v.1 ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) = 1 := by
          have hcoe := Finset.sum_coe_sort σ₀.vertices
            (fun v => (∑ σ ∈ C, w σ)⁻¹ *
              ∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹)
          rw [hcoe, ← Finset.mul_sum]
          have hswap : ∑ v ∈ σ₀.vertices,
              ∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹ =
              ∑ σ ∈ C, w σ := by
            have h1' : ∑ v ∈ σ₀.vertices,
                ∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹ =
                ∑ σ ∈ C, ∑ v ∈ σ₀.vertices,
                  (if v ∈ σ.vertices then w σ * (σ.vertices.card : ℝ)⁻¹ else 0) := by
              simp_rw [Finset.sum_filter]; exact Finset.sum_comm
            rw [h1']
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have hf : σ₀.vertices.filter (fun v => v ∈ σ.vertices) = σ.vertices := by
              ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv => hmax σ hσ hv
            rw [← Finset.sum_filter (p := fun v => v ∈ σ.vertices), hf, Finset.sum_const,
              nsmul_eq_mul, mul_comm, mul_assoc]
            have hne : (σ.vertices.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr σ.nonempty.card_pos.ne'
            rw [inv_mul_cancel₀ hne, mul_one]
          rw [hswap, inv_mul_cancel₀ hM.ne']
        rw [ha, hb, sub_self]
      have hdiff_pt : ∑ v : σ₀.vertices, diff v • (v : EuclideanSpace ℝ (Fin n)) = 0 := by
        simp only [diff, sub_smul, Finset.sum_sub_distrib]
        have ha : (∑ v : σ₀.vertices, (if v.1 ∈ ρ.vertices then u v.1 else 0) •
            (v : EuclideanSpace ℝ (Fin n))) =
            (∑ σ ∈ C, w σ)⁻¹ • ∑ σ ∈ C, w σ • barycenter σ := by
          have hcoe := Finset.sum_coe_sort σ₀.vertices
            (fun v => (if v ∈ ρ.vertices then u v else 0) • v)
          rw [hcoe]
          have : ∑ v ∈ σ₀.vertices, (if v ∈ ρ.vertices then u v else 0) • v =
              ∑ v ∈ σ₀.vertices.filter (· ∈ ρ.vertices), u v • v := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
          have hf : σ₀.vertices.filter (· ∈ ρ.vertices) = ρ.vertices := by
            ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv => hρσ hv
          rw [this, hf, hu_pt]
        have hb : (∑ v : σ₀.vertices, ((∑ σ ∈ C, w σ)⁻¹ *
              ∑ σ ∈ C.filter (fun σ => v.1 ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) •
              (v : EuclideanSpace ℝ (Fin n))) =
            (∑ σ ∈ C, w σ)⁻¹ • ∑ σ ∈ C, w σ • barycenter σ := by
          have hcoe := Finset.sum_coe_sort σ₀.vertices (fun v => ((∑ σ ∈ C, w σ)⁻¹ *
              ∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹) • v)
          rw [hcoe, ← h1]
        rw [ha, hb, sub_self]
      intro v hv
      have hv0 := σ₀.affineIndep.eq_zero_of_sum_eq_zero hdiff_sum hdiff_pt ⟨v, hv⟩ (Finset.mem_univ _)
      dsimp [diff] at hv0
      by_contra hv_not
      simp only [hv_not, ↓reduceIte, zero_sub, neg_eq_zero] at hv0
      have hpos : 0 < (∑ σ ∈ C, w σ)⁻¹ *
          ∑ σ ∈ C.filter (fun σ => v ∈ σ.vertices), w σ * (σ.vertices.card : ℝ)⁻¹ := by
        refine mul_pos (inv_pos.mpr hM) (Finset.sum_pos' (fun σ hσ => ?_) ⟨σ₀, ?_, ?_⟩)
        · exact mul_nonneg (hw σ (Finset.mem_filter.mp hσ).1).le (inv_nonneg.mpr (Nat.cast_nonneg _))
        · exact Finset.mem_filter.mpr ⟨hσ₀, hv⟩
        · exact mul_pos (hw σ₀ hσ₀) (inv_pos.mpr (Nat.cast_pos.mpr σ₀.nonempty.card_pos))
      exact hpos.ne' hv0
    have hσ₁_sub : σ₁.vertices ⊆ ρ.vertices :=
      hsub_of C₁ hC₁ σ₁ hσ₁_mem hmax₁ w₁ hw₁ hM₁_pos hz_ρ hρ₁
    have hσ₂_sub : σ₂.vertices ⊆ ρ.vertices :=
      hsub_of C₂ hC₂ σ₂ hσ₂_mem hmax₂ w₂ hw₂ hM₂_pos (by dsimp [z] at hz_ρ; rwa [hsum, hpt] at hz_ρ) hρ₂
    have hσ_eq : σ₁ = σ₂ := simplex_eq_of_vertices_eq
      (Finset.Subset.antisymm (hσ₁_sub.trans hρ₂) (hσ₂_sub.trans hρ₁))
    subst hσ_eq
    have hw_le : ∀ (Ca Cb : Finset (Simplex n)) (hCa : FaceChain K Ca) (hCb : FaceChain K Cb)
        (hσa : σ₁ ∈ Ca) (hσb : σ₁ ∈ Cb)
        (hmaxa : ∀ σ ∈ Ca, σ.IsFace σ₁) (hmaxb : ∀ σ ∈ Cb, σ.IsFace σ₁)
        (wa wb : Simplex n → ℝ) (hwa : ∀ σ ∈ Ca, 0 < wa σ) (hwb : ∀ σ ∈ Cb, 0 < wb σ)
        (hsum_ab : ∑ σ ∈ Ca, wa σ = ∑ σ ∈ Cb, wb σ)
        (hpt_ab : ∑ σ ∈ Ca, wa σ • barycenter σ = ∑ σ ∈ Cb, wb σ • barycenter σ),
        wb σ₁ ≤ wa σ₁ := by
      intro Ca Cb hCa hCb hσa hσb hmaxa hmaxb wa wb hwa hwb hsum_ab hpt_ab
      by_cases h_emp : (Ca.erase σ₁).Nonempty
      · have hCa' := faceChain_subset hCa (Finset.erase_subset _ _) h_emp
        obtain ⟨σ_prev, hσ_prev_mem, hprev_max⟩ := faceChain_exists_max hCa'
        have hσ_prev_ne : σ_prev ≠ σ₁ := (Finset.mem_erase.mp hσ_prev_mem).1
        have hσ_prev_face : σ_prev.IsFace σ₁ := hmaxa σ_prev (Finset.erase_subset _ _ hσ_prev_mem)
        have hv_ex : ∃ v ∈ σ₁.vertices, v ∉ σ_prev.vertices := by
          by_contra h_all
          push Not at h_all
          exact hσ_prev_ne (simplex_eq_of_vertices_eq (Finset.Subset.antisymm hσ_prev_face h_all))
        rcases hv_ex with ⟨v, hv₁, hv_not_prev⟩
        rw [sum_barycenter_eq_sum_vertices hmaxa wa, sum_barycenter_eq_sum_vertices hmaxb wb] at hpt_ab
        let d : σ₁.vertices → ℝ := fun u =>
          (∑ σ ∈ Ca.filter (fun σ => u.1 ∈ σ.vertices), wa σ * (σ.vertices.card : ℝ)⁻¹) -
          (∑ σ ∈ Cb.filter (fun σ => u.1 ∈ σ.vertices), wb σ * (σ.vertices.card : ℝ)⁻¹)
        have hd_sum : ∑ u : σ₁.vertices, d u = 0 := by
          simp only [d, Finset.sum_sub_distrib]
          have hsum_side : ∀ (Cx : Finset (Simplex n)) (hmaxx : ∀ σ ∈ Cx, σ.IsFace σ₁)
              (wx : Simplex n → ℝ),
              (∑ u : σ₁.vertices, ∑ σ ∈ Cx.filter (fun σ => u.1 ∈ σ.vertices),
                wx σ * (σ.vertices.card : ℝ)⁻¹) = ∑ σ ∈ Cx, wx σ := by
            intro Cx hmaxx wx
            have hcoe := Finset.sum_coe_sort σ₁.vertices
              (fun u => ∑ σ ∈ Cx.filter (fun σ => u ∈ σ.vertices), wx σ * (σ.vertices.card : ℝ)⁻¹)
            rw [hcoe]
            have hswap : ∑ u ∈ σ₁.vertices, ∑ σ ∈ Cx.filter (fun σ => u ∈ σ.vertices),
                wx σ * (σ.vertices.card : ℝ)⁻¹ =
                ∑ σ ∈ Cx, ∑ u ∈ σ₁.vertices,
                  (if u ∈ σ.vertices then wx σ * (σ.vertices.card : ℝ)⁻¹ else 0) := by
              simp_rw [Finset.sum_filter]; exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have hf : σ₁.vertices.filter (fun u => u ∈ σ.vertices) = σ.vertices := by
              ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hu => hmaxx σ hσ hu
            rw [← Finset.sum_filter (p := fun u => u ∈ σ.vertices), hf, Finset.sum_const,
              nsmul_eq_mul, mul_comm, mul_assoc]
            have hne : (σ.vertices.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr σ.nonempty.card_pos.ne'
            rw [inv_mul_cancel₀ hne, mul_one]
          rw [hsum_side Ca hmaxa wa, hsum_side Cb hmaxb wb, hsum_ab, sub_self]
        have hd_pt : ∑ u : σ₁.vertices, d u • (u : EuclideanSpace ℝ (Fin n)) = 0 := by
          simp only [d, sub_smul, Finset.sum_sub_distrib]
          have hcoeA := Finset.sum_coe_sort σ₁.vertices
            (fun u => (∑ σ ∈ Ca.filter (fun σ => u ∈ σ.vertices), wa σ * (σ.vertices.card : ℝ)⁻¹) • u)
          have hcoeB := Finset.sum_coe_sort σ₁.vertices
            (fun u => (∑ σ ∈ Cb.filter (fun σ => u ∈ σ.vertices), wb σ * (σ.vertices.card : ℝ)⁻¹) • u)
          rw [hcoeA, hcoeB, hpt_ab, sub_self]
        have hv0 := σ₁.affineIndep.eq_zero_of_sum_eq_zero hd_sum hd_pt ⟨v, hv₁⟩ (Finset.mem_univ _)
        dsimp [d] at hv0
        have hfilt_a : Ca.filter (fun σ => v ∈ σ.vertices) = {σ₁} := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hσCa, hvσ⟩; by_contra hne
            exact hv_not_prev (hprev_max σ (Finset.mem_erase.mpr ⟨hne, hσCa⟩) hvσ)
          · rintro rfl; exact ⟨hσa, hv₁⟩
        rw [hfilt_a, Finset.sum_singleton] at hv0
        have hle_b : wb σ₁ * (σ₁.vertices.card : ℝ)⁻¹ ≤
            ∑ σ ∈ Cb.filter (fun σ => v ∈ σ.vertices), wb σ * (σ.vertices.card : ℝ)⁻¹ :=
          Finset.single_le_sum (f := fun σ => wb σ * (σ.vertices.card : ℝ)⁻¹)
            (fun σ hσ => mul_nonneg (hwb σ (Finset.mem_filter.mp hσ).1).le
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (Finset.mem_filter.mpr ⟨hσb, hv₁⟩)
        have hcard_pos : (0 : ℝ) < (σ₁.vertices.card : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr σ₁.nonempty.card_pos)
        rw [← sub_eq_zero.mp hv0] at hle_b
        exact le_of_mul_le_mul_right hle_b hcard_pos
      · rw [Finset.not_nonempty_iff_eq_empty] at h_emp
        have hCa_eq : Ca = {σ₁} := by
          ext σ; simp only [Finset.mem_singleton]
          constructor
          · intro hσ; by_contra hne
            have : σ ∈ Ca.erase σ₁ := Finset.mem_erase.mpr ⟨hne, hσ⟩
            rw [h_emp] at this; exact Finset.notMem_empty _ this
          · rintro rfl; exact hσa
        rw [hCa_eq, Finset.sum_singleton] at hsum_ab
        rw [hsum_ab]
        exact Finset.single_le_sum (fun σ hσ => (hwb σ hσ).le) hσb
    have hw_max_eq : w₁ σ₁ = w₂ σ₁ := le_antisymm
      (hw_le C₂ C₁ hC₂ hC₁ hσ₂_mem hσ₁_mem hmax₂ hmax₁ w₂ w₁ hw₂ hw₁ hsum.symm hpt.symm)
      (hw_le C₁ C₂ hC₁ hC₂ hσ₁_mem hσ₂_mem hmax₁ hmax₂ w₁ w₂ hw₁ hw₂ hsum hpt)
    have hsum' : ∑ σ ∈ C₁.erase σ₁, w₁ σ = ∑ σ ∈ C₂.erase σ₁, w₂ σ := by
      have h1 := Finset.add_sum_erase C₁ w₁ hσ₁_mem
      have h2 := Finset.add_sum_erase C₂ w₂ hσ₂_mem
      linarith
    have hpt' : ∑ σ ∈ C₁.erase σ₁, w₁ σ • barycenter σ =
        ∑ σ ∈ C₂.erase σ₁, w₂ σ • barycenter σ := by
      have h1 := Finset.add_sum_erase C₁ (fun σ => w₁ σ • barycenter σ) hσ₁_mem
      have h2 := Finset.add_sum_erase C₂ (fun σ => w₂ σ • barycenter σ) hσ₂_mem
      rw [← h1, ← h2, hw_max_eq] at hpt
      exact add_left_cancel hpt
    by_cases h1_ne : (C₁.erase σ₁).Nonempty
    · have h2_ne : (C₂.erase σ₁).Nonempty := by
        by_contra h_emp
        rw [Finset.not_nonempty_iff_eq_empty] at h_emp
        rw [h_emp, Finset.sum_empty] at hsum'
        have hpos : 0 < ∑ σ ∈ C₁.erase σ₁, w₁ σ :=
          Finset.sum_pos (fun σ hσ => hw₁ σ (Finset.erase_subset _ _ hσ)) h1_ne
        exact hpos.ne' hsum'
      have hcard_lt : (C₁.erase σ₁).card + (C₂.erase σ₁).card ≤ N := by
        rw [Finset.card_erase_of_mem hσ₁_mem, Finset.card_erase_of_mem hσ₂_mem]
        have := hC₁.1.card_pos
        have := hC₂.1.card_pos
        omega
      obtain ⟨hC_er_eq, hw_er_eq⟩ := ih (C₁.erase σ₁) (C₂.erase σ₁) hcard_lt
        (faceChain_subset hC₁ (Finset.erase_subset _ _) h1_ne)
        (faceChain_subset hC₂ (Finset.erase_subset _ _) h2_ne)
        w₁ w₂ (fun σ hσ => hw₁ σ (Finset.erase_subset _ _ hσ))
        (fun σ hσ => hw₂ σ (Finset.erase_subset _ _ hσ)) hsum' hpt'
      constructor
      · rw [← Finset.insert_erase hσ₁_mem, ← Finset.insert_erase hσ₂_mem, hC_er_eq]
      · intro σ hσ
        by_cases hσ1 : σ = σ₁
        · subst hσ1; exact hw_max_eq
        · exact hw_er_eq σ (Finset.mem_erase.mpr ⟨hσ1, hσ⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at h1_ne
      have h2_emp : C₂.erase σ₁ = ∅ := by
        by_contra h_ne
        have h_ne' : (C₂.erase σ₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr h_ne
        rw [h1_ne, Finset.sum_empty] at hsum'
        have hpos : 0 < ∑ σ ∈ C₂.erase σ₁, w₂ σ :=
          Finset.sum_pos (fun σ hσ => hw₂ σ (Finset.erase_subset _ _ hσ)) h_ne'
        exact hpos.ne' hsum'.symm
      have hC₁_eq : C₁ = {σ₁} := by
        rw [← Finset.insert_erase hσ₁_mem, h1_ne]; simp
      have hC₂_eq : C₂ = {σ₁} := by
        rw [← Finset.insert_erase hσ₂_mem, h2_emp]; simp
      rw [hC₁_eq, hC₂_eq]
      refine ⟨rfl, fun σ hσ => ?_⟩
      rw [Finset.mem_singleton.mp hσ, hw_max_eq]

private lemma faceChain_inter {n : ℕ} [DecidableEq (Simplex n)]
    {K : EuclideanComplex n} {C₁ C₂ : Finset (Simplex n)}
    (hC₁ : FaceChain K C₁) (hC₂ : FaceChain K C₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x ∈ convexHull ℝ (C₁.image barycenter : Set (EuclideanSpace ℝ (Fin n))))
    (hx₂ : x ∈ convexHull ℝ (C₂.image barycenter : Set (EuclideanSpace ℝ (Fin n)))) :
    (C₁ ∩ C₂).Nonempty ∧
      x ∈ convexHull ℝ ((C₁ ∩ C₂).image barycenter : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  have h1 := (Finset.mem_convexHull' (R := ℝ) (s := C₁.image barycenter) (x := x)).mp hx₁
  have h2 := (Finset.mem_convexHull' (R := ℝ) (s := C₂.image barycenter) (x := x)).mp hx₂
  rcases h1 with ⟨u₁, hu₁_nn, hu₁_sum, hu₁_pt⟩
  rcases h2 with ⟨u₂, hu₂_nn, hu₂_sum, hu₂_pt⟩
  have hinj₁ := (barycenter_injOn K).mono (fun σ hσ => hC₁.2.1 σ hσ)
  have hinj₂ := (barycenter_injOn K).mono (fun σ hσ => hC₂.2.1 σ hσ)
  let S₁ := C₁.filter (fun σ => 0 < u₁ (barycenter σ))
  let S₂ := C₂.filter (fun σ => 0 < u₂ (barycenter σ))
  have hsum_eq₁ : ∑ σ ∈ S₁, u₁ (barycenter σ) = 1 := by
    rw [← hu₁_sum]
    have hbij : ∑ y ∈ C₁.image barycenter, u₁ y = ∑ σ ∈ C₁, u₁ (barycenter σ) := by
      symm
      refine Finset.sum_bij (fun σ _ => barycenter σ)
        (fun σ hσ => Finset.mem_image_of_mem _ hσ)
        (fun σ₁ h₁ σ₂ h₂ h => hinj₁ h₁ h₂ h)
        (fun y hy => by rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    split_ifs with hpos
    · rfl
    · exact le_antisymm (hu₁_nn _ (Finset.mem_image_of_mem _ hσ)) (not_lt.mp hpos)
  have hsum_eq₂ : ∑ σ ∈ S₂, u₂ (barycenter σ) = 1 := by
    rw [← hu₂_sum]
    have hbij : ∑ y ∈ C₂.image barycenter, u₂ y = ∑ σ ∈ C₂, u₂ (barycenter σ) := by
      symm
      refine Finset.sum_bij (fun σ _ => barycenter σ)
        (fun σ hσ => Finset.mem_image_of_mem _ hσ)
        (fun σ₁ h₁ σ₂ h₂ h => hinj₂ h₁ h₂ h)
        (fun y hy => by rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    split_ifs with hpos
    · rfl
    · exact le_antisymm (hu₂_nn _ (Finset.mem_image_of_mem _ hσ)) (not_lt.mp hpos)
  have hS₁_ne : S₁.Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    rw [h_emp, Finset.sum_empty] at hsum_eq₁
    norm_num at hsum_eq₁
  have hS₂_ne : S₂.Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    rw [h_emp, Finset.sum_empty] at hsum_eq₂
    norm_num at hsum_eq₂
  have hpt_eq₁ : ∑ σ ∈ S₁, u₁ (barycenter σ) • barycenter σ = x := by
    rw [← hu₁_pt]
    have hbij : ∑ y ∈ C₁.image barycenter, u₁ y • y =
        ∑ σ ∈ C₁, u₁ (barycenter σ) • barycenter σ := by
      symm
      refine Finset.sum_bij (fun σ _ => barycenter σ)
        (fun σ hσ => Finset.mem_image_of_mem _ hσ)
        (fun σ₁ h₁ σ₂ h₂ h => hinj₁ h₁ h₂ h)
        (fun y hy => by rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    split_ifs with hpos
    · rfl
    · have h0 : u₁ (barycenter σ) = 0 :=
        le_antisymm (by linarith) (hu₁_nn _ (Finset.mem_image_of_mem _ hσ))
      simp [h0]
  have hpt_eq₂ : ∑ σ ∈ S₂, u₂ (barycenter σ) • barycenter σ = x := by
    rw [← hu₂_pt]
    have hbij : ∑ y ∈ C₂.image barycenter, u₂ y • y =
        ∑ σ ∈ C₂, u₂ (barycenter σ) • barycenter σ := by
      symm
      refine Finset.sum_bij (fun σ _ => barycenter σ)
        (fun σ hσ => Finset.mem_image_of_mem _ hσ)
        (fun σ₁ h₁ σ₂ h₂ h => hinj₂ h₁ h₂ h)
        (fun y hy => by rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    split_ifs with hpos
    · rfl
    · have h0 : u₂ (barycenter σ) = 0 :=
        le_antisymm (by linarith) (hu₂_nn _ (Finset.mem_image_of_mem _ hσ))
      simp [h0]
  obtain ⟨hS_eq, _⟩ := faceChain_weights_eq (S₁.card + S₂.card) S₁ S₂ le_rfl
    (faceChain_subset hC₁ (Finset.filter_subset _ _) hS₁_ne)
    (faceChain_subset hC₂ (Finset.filter_subset _ _) hS₂_ne)
    (fun σ => u₁ (barycenter σ)) (fun σ => u₂ (barycenter σ))
    (fun _ hσ => (Finset.mem_filter.mp hσ).2)
    (fun _ hσ => (Finset.mem_filter.mp hσ).2)
    (hsum_eq₁.trans hsum_eq₂.symm)
    (hpt_eq₁.trans hpt_eq₂.symm)
  have hS₁_sub : S₁ ⊆ C₁ ∩ C₂ := by
    intro σ hσ
    refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hσ).1, ?_⟩
    rw [hS_eq] at hσ
    exact (Finset.mem_filter.mp hσ).1
  refine ⟨hS₁_ne.mono hS₁_sub, ?_⟩
  refine convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image hS₁_sub)) ?_
  rw [Finset.mem_convexHull']
  refine ⟨u₁, fun y hy => ?_, ?_, ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩
    exact (Finset.mem_filter.mp hσ).2.le
  · rw [← hsum_eq₁]
    refine Finset.sum_bij (fun y _ => y)
      (fun y hy => hy) (fun _ _ _ _ h => h) (fun y hy => ⟨y, hy, rfl⟩) (fun _ _ => rfl) |>.trans ?_
    refine Finset.sum_bij (fun y _ => y)
      (fun y hy => hy) (fun _ _ _ _ h => h) (fun y hy => ⟨y, hy, rfl⟩) (fun _ _ => rfl) |>.symm.trans ?_
    symm
    refine Finset.sum_bij (fun σ _ => barycenter σ)
      (fun σ hσ => Finset.mem_image_of_mem _ hσ)
      (fun σ₁ h₁ σ₂ h₂ h => hinj₁ (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂) h)
      (fun y hy => by rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩)
      (fun _ _ => rfl)
  · rw [← hpt_eq₁]
    symm
    refine Finset.sum_bij (fun σ _ => barycenter σ)
      (fun σ hσ => Finset.mem_image_of_mem _ hσ)
      (fun σ₁ h₁ σ₂ h₂ h => hinj₁ (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂) h)
      (fun y hy => by rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩)
      (fun _ _ => rfl)

private lemma barycentricSubdiv_simplices_finite {n : ℕ} (K : EuclideanComplex n) (hfin : K.IsFinite) :
    ({τ : Simplex n | ∃ C : Finset (Simplex n), FaceChain K C ∧ τ.vertices = C.image barycenter}).Finite := by
  classical
  let V : Finset (Finset (EuclideanSpace ℝ (Fin n))) :=
    hfin.toFinset.powerset.image (fun C => C.image barycenter)
  have hsub : {τ : Simplex n | ∃ C : Finset (Simplex n),
      FaceChain K C ∧ τ.vertices = C.image barycenter} ⊆
      Simplex.vertices ⁻¹' (V : Set (Finset (EuclideanSpace ℝ (Fin n)))) := by
    intro τ ⟨C, hC, hτ⟩
    simp only [Set.mem_preimage, Finset.mem_coe, V, Finset.mem_image, Finset.mem_powerset]
    exact ⟨C, fun σ hσ => hfin.mem_toFinset.mpr (hC.2.1 σ hσ), hτ.symm⟩
  refine Set.Finite.subset ?_ hsub
  exact V.finite_toSet.preimage (fun _ _ _ _ h => simplex_eq_of_vertices_eq h)

private noncomputable def barycentricSubdiv {n : ℕ} (K : EuclideanComplex n) (hfin : K.IsFinite) :
    EuclideanComplex n where
  simplices := {τ : Simplex n | ∃ C : Finset (Simplex n), FaceChain K C ∧ τ.vertices = C.image barycenter}
  locallyFinite := fun _ => by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    have := (barycentricSubdiv_simplices_finite K hfin).to_subtype
    exact Set.toFinite _
  face_closed := by
    classical
    rintro σ τ ⟨C, hC, hσ_eq⟩ hface
    let C' := C.filter (fun s => barycenter s ∈ τ.vertices)
    have hτ_eq : τ.vertices = C'.image barycenter := by
      ext v
      simp only [C', Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hv
        have hv_σ : v ∈ σ.vertices := hface hv
        rw [hσ_eq] at hv_σ
        rcases Finset.mem_image.mp hv_σ with ⟨s, hsC, rfl⟩
        exact ⟨s, ⟨hsC, hv⟩, rfl⟩
      · rintro ⟨s, ⟨_, hvs⟩, rfl⟩
        exact hvs
    have hC'_ne : C'.Nonempty := by
      obtain ⟨v, hv⟩ := τ.nonempty
      rw [hτ_eq] at hv
      rcases Finset.mem_image.mp hv with ⟨s, hs, _⟩
      exact ⟨s, hs⟩
    exact ⟨C', faceChain_subset hC (Finset.filter_subset _ _) hC'_ne, hτ_eq⟩
  inter_face := by
    classical
    rintro σ₁ σ₂ ⟨C₁, hC₁, hσ₁⟩ ⟨C₂, hC₂, hσ₂⟩ ⟨x, hx₁, hx₂⟩
    have hx₁' : x ∈ convexHull ℝ (C₁.image barycenter : Set (EuclideanSpace ℝ (Fin n))) := by
      simpa [Simplex.carrier, hσ₁] using hx₁
    have hx₂' : x ∈ convexHull ℝ (C₂.image barycenter : Set (EuclideanSpace ℝ (Fin n))) := by
      simpa [Simplex.carrier, hσ₂] using hx₂
    obtain ⟨hinter_ne, hinter_mem⟩ := faceChain_inter hC₁ hC₂ hx₁' hx₂'
    have hinter_chain : FaceChain K (C₁ ∩ C₂) :=
      faceChain_subset hC₁ Finset.inter_subset_left hinter_ne
    let τ : Simplex n :=
      { vertices := (C₁ ∩ C₂).image barycenter
        nonempty := hinter_ne.image barycenter
        affineIndep := faceChain_affineIndep hinter_chain }
    refine ⟨τ, ⟨C₁ ∩ C₂, hinter_chain, rfl⟩, ?_, ?_, ?_⟩
    · intro v hv
      rw [hσ₁]
      exact Finset.image_subset_image Finset.inter_subset_left hv
    · intro v hv
      rw [hσ₂]
      exact Finset.image_subset_image Finset.inter_subset_right hv
    · refine Set.Subset.antisymm ?_ ?_
      · intro y hy
        refine ⟨?_, ?_⟩
        · exact convexHull_mono (by rw [hσ₁]; exact Finset.coe_subset.mpr (Finset.image_subset_image Finset.inter_subset_left)) hy
        · exact convexHull_mono (by rw [hσ₂]; exact Finset.coe_subset.mpr (Finset.image_subset_image Finset.inter_subset_right)) hy
      · rintro y ⟨hy₁, hy₂⟩
        have hy₁' : y ∈ convexHull ℝ (C₁.image barycenter : Set (EuclideanSpace ℝ (Fin n))) := by
          simpa [Simplex.carrier, hσ₁] using hy₁
        have hy₂' : y ∈ convexHull ℝ (C₂.image barycenter : Set (EuclideanSpace ℝ (Fin n))) := by
          simpa [Simplex.carrier, hσ₂] using hy₂
        exact (faceChain_inter hC₁ hC₂ hy₁' hy₂').2

private lemma barycentricSubdiv_isFinite {n : ℕ} (K : EuclideanComplex n) (hfin : K.IsFinite) :
    (barycentricSubdiv K hfin).IsFinite :=
  barycentricSubdiv_simplices_finite K hfin

private lemma telescoping_diff_sum (T : Finset ℝ) :
    ∀ (N : ℕ) (a : ℝ), a ∈ T → (T.filter (· ≤ a)).card ≤ N →
      ∑ t ∈ T.filter (· ≤ a),
        (t - if h : (T.filter (· < t)).Nonempty then (T.filter (· < t)).max' h else 0) = a := by
  intro N
  induction N with
  | zero =>
    intro a ha hN
    exfalso
    have hpos : 0 < (T.filter (· ≤ a)).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
    omega
  | succ N ih =>
    intro a ha hN
    by_cases hlt : (T.filter (· < a)).Nonempty
    · let b := (T.filter (· < a)).max' hlt
      have hb_mem : b ∈ T.filter (· < a) := Finset.max'_mem _ hlt
      have hbT : b ∈ T := (Finset.mem_filter.mp hb_mem).1
      have hba : b < a := (Finset.mem_filter.mp hb_mem).2
      have hsplit : T.filter (· ≤ a) = insert a (T.filter (· ≤ b)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨htT, hta⟩
          rcases eq_or_lt_of_le hta with rfl | hlt_ta
          · exact Or.inl rfl
          · exact Or.inr ⟨htT, Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨htT, hlt_ta⟩)⟩
        · rintro (rfl | ⟨htT, htb⟩)
          · exact ⟨ha, le_rfl⟩
          · exact ⟨htT, le_trans htb hba.le⟩
      have ha_not : a ∉ T.filter (· ≤ b) := by
        intro h
        exact absurd (Finset.mem_filter.mp h).2 (not_le_of_gt hba)
      have hcard_lt : (T.filter (· ≤ b)).card ≤ N := by
        rw [hsplit, Finset.card_insert_of_notMem ha_not] at hN
        omega
      rw [hsplit, Finset.sum_insert ha_not]
      simp only [hlt, ↓reduceDIte]
      have hih := ih b hbT hcard_lt
      linarith
    · have huniq : T.filter (· ≤ a) = {a} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨htT, hta⟩
          rcases eq_or_lt_of_le hta with rfl | hlt_ta
          · rfl
          · exfalso
            exact hlt ⟨t, Finset.mem_filter.mpr ⟨htT, hlt_ta⟩⟩
        · rintro rfl
          exact ⟨ha, le_rfl⟩
      rw [huniq, Finset.sum_singleton]
      simp [hlt]

private lemma barycentricSubdiv_isSubdivision {n : ℕ} (K : EuclideanComplex n) (hfin : K.IsFinite) :
    (barycentricSubdiv K hfin).IsSubdivision K := by
  classical
  have hsub_K : ∀ τ ∈ (barycentricSubdiv K hfin).simplices, ∃ σ ∈ K.simplices, τ.carrier ⊆ σ.carrier := by
    rintro τ ⟨C, hC, hτ⟩
    obtain ⟨σ_max, hσ_max, hmax⟩ := faceChain_exists_max hC
    refine ⟨σ_max, hC.2.1 σ_max hσ_max, ?_⟩
    unfold Simplex.carrier
    refine convexHull_min (fun v hv => ?_) (convex_convexHull ℝ _)
    rw [hτ] at hv
    rcases Finset.mem_image.mp hv with ⟨s, hsC, rfl⟩
    exact convexHull_mono (hmax s hsC) (barycenter_mem_carrier s)
  refine ⟨Set.Subset.antisymm ?_ ?_, hsub_K⟩
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ, hxτ⟩
    obtain ⟨σ, hσ, hsub⟩ := hsub_K τ hτ
    exact Set.mem_biUnion hσ (hsub hxτ)
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨σ, hσK, hxσ⟩
    rcases (Finset.mem_convexHull' (R := ℝ) (s := σ.vertices) (x := x)).mp hxσ with
      ⟨c, hc_nn, hc_sum, hc_pt⟩
    let T : Finset ℝ := (σ.vertices.image c).filter (0 < ·)
    have hT_ne : T.Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      have hc0 : ∀ v ∈ σ.vertices, c v = 0 := by
        intro v hv
        by_contra hne
        have hpos : 0 < c v := lt_of_le_of_ne (hc_nn v hv) (Ne.symm hne)
        have : c v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, hpos⟩
        rw [h_emp] at this
        exact Finset.notMem_empty _ this
      have : ∑ v ∈ σ.vertices, c v = 0 := Finset.sum_eq_zero hc0
      linarith
    let S : ℝ → Finset (EuclideanSpace ℝ (Fin n)) := fun t => σ.vertices.filter (fun v => t ≤ c v)
    have hS_ne : ∀ t ∈ T, (S t).Nonempty := by
      intro t ht
      rcases Finset.mem_image.mp (Finset.mem_filter.mp ht).1 with ⟨v, hv, rfl⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩⟩
    let faceOf : ∀ t ∈ T, Simplex n := fun t ht =>
      { vertices := S t
        nonempty := hS_ne t ht
        affineIndep := by
          let hincl : S t ↪ σ.vertices :=
            ⟨fun v => ⟨v.1, (Finset.mem_filter.mp v.2).1⟩,
             fun v₁ v₂ h => Subtype.ext (congrArg (fun z : σ.vertices => z.1) h)⟩
          exact σ.affineIndep.comp_embedding hincl }
    let C : Finset (Simplex n) := T.attach.image (fun t => faceOf t.1 t.2)
    have hC_chain : FaceChain K C := by
      refine ⟨(T.attach_nonempty_iff.mpr hT_ne).image _, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_image.mp hs with ⟨⟨t, ht⟩, _, rfl⟩
        exact K.face_closed hσK (Finset.filter_subset _ _)
      · intro s₁ hs₁ s₂ hs₂
        rcases Finset.mem_image.mp hs₁ with ⟨⟨t₁, ht₁⟩, _, rfl⟩
        rcases Finset.mem_image.mp hs₂ with ⟨⟨t₂, ht₂⟩, _, rfl⟩
        rcases le_total t₁ t₂ with hle | hle
        · right
          intro v hv
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, le_trans hle (Finset.mem_filter.mp hv).2⟩
        · left
          intro v hv
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, le_trans hle (Finset.mem_filter.mp hv).2⟩
    let τ : Simplex n :=
      { vertices := C.image barycenter
        nonempty := hC_chain.1.image barycenter
        affineIndep := faceChain_affineIndep hC_chain }
    refine Set.mem_biUnion (x := τ) ⟨C, hC_chain, rfl⟩ ?_
    let prev : ℝ → ℝ := fun t =>
      if h : (T.filter (· < t)).Nonempty then (T.filter (· < t)).max' h else 0
    have hprev_lt : ∀ t ∈ T, prev t < t := by
      intro t ht
      dsimp [prev]
      split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
      · exact (Finset.mem_filter.mp ht).2
    have hc_eq_sum : ∀ v ∈ σ.vertices,
        c v = ∑ t ∈ T.filter (fun t => v ∈ S t), (t - prev t) := by
      intro v hv
      by_cases hv0 : c v = 0
      · rw [hv0]
        symm
        refine Finset.sum_eq_zero fun t ht => ?_
        have htT := (Finset.mem_filter.mp ht).1
        have htc : t ≤ c v := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2
        have ht_pos : 0 < t := (Finset.mem_filter.mp htT).2
        linarith
      · have hv_pos : 0 < c v := lt_of_le_of_ne (hc_nn v hv) (Ne.symm hv0)
        have hcvT : c v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, hv_pos⟩
        have hf : T.filter (fun t => v ∈ S t) = T.filter (· ≤ c v) := by
          ext t
          simp only [Finset.mem_filter, S]
          tauto
        rw [hf]
        exact (telescoping_diff_sum T (T.filter (· ≤ c v)).card (c v) hcvT le_rfl).symm
    have hx_eq : x = ∑ t ∈ T.attach,
        ((t.1 - prev t.1) * ((S t.1).card : ℝ)) • barycenter (faceOf t.1 t.2) := by
      rw [← hc_pt]
      have h1 : ∑ v ∈ σ.vertices, c v • v =
          ∑ v ∈ σ.vertices, ∑ t ∈ T.filter (fun t => v ∈ S t), (t - prev t) • v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hc_eq_sum v hv, Finset.sum_smul]
      rw [h1]
      have h2 : ∑ v ∈ σ.vertices, ∑ t ∈ T.filter (fun t => v ∈ S t), (t - prev t) • v =
          ∑ t ∈ T, ∑ v ∈ S t, (t - prev t) • v := by
        have h_ite : ∀ v ∈ σ.vertices,
            ∑ t ∈ T.filter (fun t => v ∈ S t), (t - prev t) • v =
            ∑ t ∈ T, (if v ∈ S t then (t - prev t) • v else 0) := fun v _ => by
          rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl h_ite, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp_rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, S]
        tauto
      rw [h2, ← Finset.sum_attach T (fun t => ∑ v ∈ S t, (t - prev t) • v)]
      refine Finset.sum_congr rfl fun ⟨t, ht⟩ _ => ?_
      rw [barycenter_def']
      dsimp [faceOf]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_smul]
      have hne : ((S t).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_ne t ht).card_pos.ne'
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hsum_w : ∑ t ∈ T.attach, (t.1 - prev t.1) * ((S t.1).card : ℝ) = 1 := by
      rw [← hc_sum]
      have h1 : ∑ v ∈ σ.vertices, c v =
          ∑ v ∈ σ.vertices, ∑ t ∈ T.filter (fun t => v ∈ S t), (t - prev t) :=
        Finset.sum_congr rfl fun v hv => hc_eq_sum v hv
      rw [h1]
      have h2 : ∑ v ∈ σ.vertices, ∑ t ∈ T.filter (fun t => v ∈ S t), (t - prev t) =
          ∑ t ∈ T, ∑ _v ∈ S t, (t - prev t) := by
        have h_ite : ∀ v ∈ σ.vertices,
            ∑ t ∈ T.filter (fun t => v ∈ S t), (t - prev t) =
            ∑ t ∈ T, (if v ∈ S t then (t - prev t) else 0) := fun v _ => by
          rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl h_ite, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, S]
        tauto
      rw [h2, ← Finset.sum_attach T (fun t => ∑ _v ∈ S t, (t - prev t))]
      refine Finset.sum_congr rfl fun ⟨t, ht⟩ _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hface_inj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ h₁ : t₁ ∈ T, ∀ h₂ : t₂ ∈ T,
        barycenter (faceOf t₁ h₁) = barycenter (faceOf t₂ h₂) → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ h₁ h₂ hb
      have hfeq := barycenter_injOn K (K.face_closed hσK (Finset.filter_subset _ _))
        (K.face_closed hσK (Finset.filter_subset _ _)) hb
      have hseq : S t₁ = S t₂ := congrArg Simplex.vertices hfeq
      rcases le_total t₁ t₂ with hle | hle
      · by_contra hne
        have hlt : t₁ < t₂ := lt_of_le_of_ne hle hne
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ht₁).1 with ⟨v, hv, hcv⟩
        have hv1 : v ∈ S t₁ := Finset.mem_filter.mpr ⟨hv, hcv.symm.le⟩
        rw [hseq] at hv1
        exact absurd (Finset.mem_filter.mp hv1).2 (not_le_of_gt (hcv ▸ hlt))
      · by_contra hne
        have hlt : t₂ < t₁ := lt_of_le_of_ne hle (Ne.symm hne)
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ht₂).1 with ⟨v, hv, hcv⟩
        have hv2 : v ∈ S t₂ := Finset.mem_filter.mpr ⟨hv, hcv.symm.le⟩
        rw [← hseq] at hv2
        exact absurd (Finset.mem_filter.mp hv2).2 (not_le_of_gt (hcv ▸ hlt))
    unfold Simplex.carrier
    rw [Finset.mem_convexHull']
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
      if h : ∃ t : T, barycenter (faceOf t.1 t.2) = y then
        (h.choose.1 - prev h.choose.1) * ((S h.choose.1).card : ℝ)
      else 0
    refine ⟨g, ?_, ?_, ?_⟩
    · intro y hy
      dsimp [g]
      split_ifs with h
      · exact mul_nonneg (sub_pos.mpr (hprev_lt h.choose.1 h.choose.2)).le (Nat.cast_nonneg _)
      · exact le_rfl
    · rw [← hsum_w]
      symm
      refine Finset.sum_bij (fun t _ => barycenter (faceOf t.1 t.2))
        (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ t)))
        ?_ ?_ ?_
      · intro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ hb
        exact Subtype.ext (hface_inj t₁ ht₁ t₂ ht₂ ht₁ ht₂ hb)
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hs with ⟨⟨t, ht⟩, _, rfl⟩
        exact ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩
      · intro ⟨t, ht⟩ _
        have hex : ∃ t' : T, barycenter (faceOf t'.1 t'.2) = barycenter (faceOf t ht) :=
          ⟨⟨t, ht⟩, rfl⟩
        dsimp [g]
        rw [dif_pos hex]
        have hteq : hex.choose.1 = t :=
          hface_inj hex.choose.1 hex.choose.2 t ht hex.choose.2 ht hex.choose_spec
        rw [hteq]
    · rw [hx_eq]
      symm
      refine Finset.sum_bij (fun t _ => barycenter (faceOf t.1 t.2))
        (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ t)))
        ?_ ?_ ?_
      · intro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ hb
        exact Subtype.ext (hface_inj t₁ ht₁ t₂ ht₂ ht₁ ht₂ hb)
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hs with ⟨⟨t, ht⟩, _, rfl⟩
        exact ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩
      · intro ⟨t, ht⟩ _
        have hex : ∃ t' : T, barycenter (faceOf t'.1 t'.2) = barycenter (faceOf t ht) :=
          ⟨⟨t, ht⟩, rfl⟩
        dsimp [g]
        rw [dif_pos hex]
        have hteq : hex.choose.1 = t :=
          hface_inj hex.choose.1 hex.choose.2 t ht hex.choose.2 ht hex.choose_spec
        rw [hteq]


private lemma dist_le_of_convexHull_bound {n : ℕ} {s : Finset (EuclideanSpace ℝ (Fin n))}
    {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ u ∈ s, ∀ v ∈ s, dist u v ≤ D) :
    Metric.diam (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) ≤ D := by
  refine Metric.diam_le_of_forall_dist_le hD fun x hx y hy => ?_
  have hx' := (Finset.mem_convexHull' (R := ℝ) (s := s) (x := x)).mp hx
  have hy' := (Finset.mem_convexHull' (R := ℝ) (s := s) (x := y)).mp hy
  rcases hx' with ⟨wx, hwx_nn, hwx_sum, hwx_pt⟩
  rcases hy' with ⟨wy, hwy_nn, hwy_sum, hwy_pt⟩
  have h_pt_bound : ∀ u ∈ s, dist u y ≤ D := by
    intro u hu
    rw [← hwy_pt, dist_eq_norm]
    have heq : u - ∑ v ∈ s, wy v • v = ∑ v ∈ s, wy v • (u - v) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwy_sum, one_smul]
    rw [heq]
    calc ‖∑ v ∈ s, wy v • (u - v)‖
        ≤ ∑ v ∈ s, ‖wy v • (u - v)‖ := norm_sum_le _ _
      _ = ∑ v ∈ s, wy v * dist u v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [norm_smul, Real.norm_of_nonneg (hwy_nn v hv), dist_eq_norm]
      _ ≤ ∑ v ∈ s, wy v * D := by
        refine Finset.sum_le_sum fun v hv =>
          mul_le_mul_of_nonneg_left (hbound u hu v hv) (hwy_nn v hv)
      _ = D := by rw [← Finset.sum_mul, hwy_sum, one_mul]
  rw [← hwx_pt, dist_eq_norm]
  have heq : (∑ u ∈ s, wx u • u) - y = ∑ u ∈ s, wx u • (u - y) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwx_sum, one_smul]
  rw [heq]
  calc ‖∑ u ∈ s, wx u • (u - y)‖
      ≤ ∑ u ∈ s, ‖wx u • (u - y)‖ := norm_sum_le _ _
    _ = ∑ u ∈ s, wx u * dist u y := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [norm_smul, Real.norm_of_nonneg (hwx_nn u hu), dist_eq_norm]
    _ ≤ ∑ u ∈ s, wx u * D := by
      refine Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (h_pt_bound u hu) (hwx_nn u hu)
    _ = D := by rw [← Finset.sum_mul, hwx_sum, one_mul]

private lemma barycenter_dist_le {n : ℕ} (s₁ s₂ σ : Simplex n)
    (h₁₂ : s₁.IsFace s₂) (h₂σ : s₂.IsFace σ) :
    dist (barycenter s₂) (barycenter s₁) ≤
      ((n : ℝ) / ((n : ℝ) + 1)) * Metric.diam σ.carrier := by
  by_cases heq : s₁.vertices = s₂.vertices
  · have : barycenter s₁ = barycenter s₂ := by
      simp [barycenter, heq]
    rw [this, dist_self]
    exact mul_nonneg (by positivity) Metric.diam_nonneg
  · have hsub : s₁.vertices ⊂ s₂.vertices := s₁.vertices.ssubset_iff_subset_ne.mpr ⟨h₁₂, heq⟩
    have hcard_lt : s₁.vertices.card < s₂.vertices.card := Finset.card_lt_card hsub
    have hcard_le : s₂.vertices.card ≤ n + 1 := by
      have h := s₂.affineIndep.card_le_finrank_succ
      rw [Fintype.card_coe] at h
      have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range (fun v : s₂.vertices => (v : EuclideanSpace ℝ (Fin n))))) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
      rw [finrank_euclideanSpace_fin] at hle
      omega
    have hm_pos : (0 : ℝ) < (s₂.vertices.card : ℝ) :=
      Nat.cast_pos.mpr s₂.nonempty.card_pos
    have hzero : ∑ v ∈ s₁.vertices, (v - barycenter s₁) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        barycenter_def', ← Finset.smul_sum, smul_smul]
      have hne : (s₁.vertices.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s₁.nonempty.card_pos.ne'
      rw [mul_inv_cancel₀ hne, one_smul, sub_self]
    have hdiff : barycenter s₂ - barycenter s₁ =
        (s₂.vertices.card : ℝ)⁻¹ • ∑ v ∈ s₂.vertices \ s₁.vertices, (v - barycenter s₁) := by
      have h1 : barycenter s₂ - barycenter s₁ =
          (s₂.vertices.card : ℝ)⁻¹ • ∑ v ∈ s₂.vertices, (v - barycenter s₁) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
          barycenter_def', ← Finset.smul_sum, smul_smul,
          inv_mul_cancel₀ hm_pos.ne', one_smul]
      rw [h1, ← Finset.sum_sdiff h₁₂, hzero, add_zero]
    have hcard_sdiff : (s₂.vertices \ s₁.vertices).card ≤ s₂.vertices.card - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h₁₂]
      have := s₁.nonempty.card_pos
      omega
    have hdiam_sdiff : ∀ v ∈ s₂.vertices \ s₁.vertices,
        ‖v - barycenter s₁‖ ≤ Metric.diam σ.carrier := by
      intro v hv
      have hv_σ : v ∈ σ.carrier :=
        convexHull_mono h₂σ (subset_convexHull ℝ _ (Finset.mem_sdiff.mp hv).1)
      have hb_σ : barycenter s₁ ∈ σ.carrier :=
        convexHull_mono (h₁₂.trans h₂σ) (barycenter_mem_carrier s₁)
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) σ.vertices.finite_toSet).isBounded hv_σ hb_σ
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc (s₂.vertices.card : ℝ)⁻¹ * ‖∑ v ∈ s₂.vertices \ s₁.vertices, (v - barycenter s₁)‖
        ≤ (s₂.vertices.card : ℝ)⁻¹ * ∑ v ∈ s₂.vertices \ s₁.vertices, ‖v - barycenter s₁‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (s₂.vertices.card : ℝ)⁻¹ * ∑ _v ∈ s₂.vertices \ s₁.vertices, Metric.diam σ.carrier :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiam_sdiff) (inv_nonneg.mpr hm_pos.le)
      _ = ((s₂.vertices \ s₁.vertices).card : ℝ) / (s₂.vertices.card : ℝ) * Metric.diam σ.carrier := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul, mul_assoc]
      _ ≤ ((s₂.vertices.card - 1 : ℕ) : ℝ) / (s₂.vertices.card : ℝ) * Metric.diam σ.carrier := by
          refine mul_le_mul_of_nonneg_right ?_ Metric.diam_nonneg
          gcongr
      _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * Metric.diam σ.carrier := by
          refine mul_le_mul_of_nonneg_right ?_ Metric.diam_nonneg
          rw [Nat.cast_sub s₂.nonempty.card_pos, Nat.cast_one]
          rw [div_le_div_iff₀ hm_pos (by positivity)]
          have hle' : (s₂.vertices.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard_le
          nlinarith

private lemma barycentricSubdiv_diam_le {n : ℕ} (K : EuclideanComplex n) (hfin : K.IsFinite)
    {τ : Simplex n} (hτ : τ ∈ (barycentricSubdiv K hfin).simplices) :
    ∃ σ ∈ K.simplices, Metric.diam τ.carrier ≤ ((n : ℝ) / ((n : ℝ) + 1)) * Metric.diam σ.carrier := by
  classical
  rcases hτ with ⟨C, hC, hτ_eq⟩
  obtain ⟨σ_max, hσ_max, hmax⟩ := faceChain_exists_max hC
  refine ⟨σ_max, hC.2.1 σ_max hσ_max, ?_⟩
  unfold Simplex.carrier
  rw [hτ_eq]
  refine dist_le_of_convexHull_bound (mul_nonneg (by positivity) Metric.diam_nonneg) ?_
  intro u hu v hv
  rcases Finset.mem_image.mp hu with ⟨s₁, hs₁, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨s₂, hs₂, rfl⟩
  rcases hC.2.2 s₁ hs₁ s₂ hs₂ with h | h
  · rw [dist_comm]
    exact barycenter_dist_le s₁ s₂ σ_max h (hmax s₂ hs₂)
  · exact barycenter_dist_le s₂ s₁ σ_max h (hmax s₁ hs₁)

private lemma iter_barycentricSubdiv {n : ℕ} (K : EuclideanComplex n) (hfin : K.IsFinite) :
    ∀ k : ℕ, ∃ K' : EuclideanComplex n, K'.IsFinite ∧ K'.IsSubdivision K ∧
      ∀ τ ∈ K'.simplices, ∃ σ ∈ K.simplices,
        Metric.diam τ.carrier ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ k * Metric.diam σ.carrier
  | 0 => ⟨K, hfin, ⟨rfl, fun σ hσ => ⟨σ, hσ, Set.Subset.rfl⟩⟩,
      fun σ hσ => ⟨σ, hσ, by simp⟩⟩
  | k + 1 => by
      obtain ⟨K', hK'_fin, hK'_sub, hK'_diam⟩ := iter_barycentricSubdiv K hfin k
      refine ⟨barycentricSubdiv K' hK'_fin, barycentricSubdiv_isFinite K' hK'_fin, ?_, ?_⟩
      · have hsub := barycentricSubdiv_isSubdivision K' hK'_fin
        refine ⟨hsub.1.trans hK'_sub.1, fun τ hτ => ?_⟩
        obtain ⟨σ', hσ', hτ_sub⟩ := hsub.2 τ hτ
        obtain ⟨σ, hσ, hσ'_sub⟩ := hK'_sub.2 σ' hσ'
        exact ⟨σ, hσ, hτ_sub.trans hσ'_sub⟩
      · intro τ hτ
        obtain ⟨σ', hσ', hdiam₁⟩ := barycentricSubdiv_diam_le K' hK'_fin hτ
        obtain ⟨σ, hσ, hdiam₂⟩ := hK'_diam σ' hσ'
        refine ⟨σ, hσ, ?_⟩
        calc Metric.diam τ.carrier
            ≤ ((n : ℝ) / ((n : ℝ) + 1)) * Metric.diam σ'.carrier := hdiam₁
          _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) *
                (((n : ℝ) / ((n : ℝ) + 1)) ^ k * Metric.diam σ.carrier) :=
              mul_le_mul_of_nonneg_left hdiam₂ (by positivity)
          _ = ((n : ℝ) / ((n : ℝ) + 1)) ^ (k + 1) * Metric.diam σ.carrier := by
              rw [pow_succ', mul_assoc]

theorem solution {n : ℕ} (K : EuclideanComplex n) (hfin : K.IsFinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : EuclideanComplex n, K'.IsFinite ∧ K'.IsSubdivision K ∧
      ∀ σ ∈ K'.simplices, Metric.diam σ.carrier < ε := by
  classical
  by_cases h_emp : K.simplices = ∅
  · refine ⟨K, hfin, ⟨rfl, fun σ hσ => ⟨σ, hσ, Set.Subset.rfl⟩⟩, fun σ hσ => ?_⟩
    rw [h_emp] at hσ
    exact absurd hσ (Set.notMem_empty _)
  · have hK_ne : hfin.toFinset.Nonempty := by
      rcases Set.nonempty_iff_ne_empty.mpr h_emp with ⟨σ, hσ⟩
      exact ⟨σ, hfin.mem_toFinset.mpr hσ⟩
    let M : ℝ := hfin.toFinset.sup' hK_ne (fun σ => Metric.diam σ.carrier)
    have hM_ge : ∀ σ ∈ K.simplices, Metric.diam σ.carrier ≤ M := fun σ hσ =>
      Finset.le_sup' (fun σ => Metric.diam σ.carrier) (hfin.mem_toFinset.mpr hσ)
    let r : ℝ := (n : ℝ) / ((n : ℝ) + 1)
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have htend : Filter.Tendsto (fun k : ℕ => r ^ k * (M + 1)) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
      simpa using h0.mul_const (M + 1)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    obtain ⟨K', hK'_fin, hK'_sub, hK'_diam⟩ := iter_barycentricSubdiv K hfin k
    refine ⟨K', hK'_fin, hK'_sub, fun τ hτ => ?_⟩
    obtain ⟨σ, hσ, hdiam⟩ := hK'_diam τ hτ
    have hM_nn : 0 ≤ M := le_trans Metric.diam_nonneg (hM_ge σ hσ)
    calc Metric.diam τ.carrier
        ≤ r ^ k * Metric.diam σ.carrier := hdiam
      _ ≤ r ^ k * M := mul_le_mul_of_nonneg_left (hM_ge σ hσ) (pow_nonneg hr_nn k)
      _ ≤ r ^ k * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr_nn k)
      _ < ε := hk
