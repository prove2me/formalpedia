-- Prove2me | solution 1 for BinaryThreeLCC.Main.cheeger_regular_multigraph
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:42:37.558149+00:00
-- url     : https://prove2.me/submissions/bca80df0-afcf-4f89-8a05-26d584e11096

import Definitions.hex_20.hex_4c.Def_BinaryThreeLCC_Main_Spectral

set_option autoImplicit false

open BinaryThreeLCC.Main

namespace P2M_2374dc64

open Matrix


lemma lambda1_eq {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (hn : 2 ≤ Fintype.card n) :
    AlonMilman.PropertyT.lambda1 A = hA.eigenvalues₀ ⟨Fintype.card n - 2, by omega⟩ := by
  unfold AlonMilman.PropertyT.lambda1
  rw [dif_pos ⟨hA, hn⟩]

lemma exists_test_vector {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (hn : 2 ≤ Fintype.card n) :
    ∃ f : n → ℝ, f ⬝ᵥ 1 = 0 ∧ 0 < f ⬝ᵥ f ∧
      f ⬝ᵥ (A *ᵥ f) ≤ AlonMilman.PropertyT.lambda1 A * (f ⬝ᵥ f) := by
  rw [lambda1_eq A hA hn]
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  set k0 : Fin (Fintype.card n) := ⟨Fintype.card n - 1, by omega⟩ with hk0
  set k1 : Fin (Fintype.card n) := ⟨Fintype.card n - 2, by omega⟩ with hk1
  set v0 : n → ℝ := ⇑(hA.eigenvectorBasis (e k0)) with hv0
  set v1 : n → ℝ := ⇑(hA.eigenvectorBasis (e k1)) with hv1
  set l0 := hA.eigenvalues₀ k0 with hl0
  set l1 := hA.eigenvalues₀ k1 with hl1
  have hl : l0 ≤ l1 := hA.eigenvalues₀_antitone (show k1 ≤ k0 by
    rw [Fin.le_def]; simp only [k0, k1]; omega)
  have hAv0 : A *ᵥ v0 = l0 • v0 := by
    have := hA.mulVec_eigenvectorBasis (e k0)
    rw [hv0, this]
    simp [Matrix.IsHermitian.eigenvalues, l0, e]
  have hAv1 : A *ᵥ v1 = l1 • v1 := by
    have := hA.mulVec_eigenvectorBasis (e k1)
    rw [hv1, this]
    simp [Matrix.IsHermitian.eigenvalues, l1, e]
  have horth := hA.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at horth
  have h00 : v0 ⬝ᵥ v0 = 1 := by
    have := horth (e k0) (e k0)
    simp only [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa using this
  have h11 : v1 ⬝ᵥ v1 = 1 := by
    have := horth (e k1) (e k1)
    simp only [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa using this
  have h01 : v0 ⬝ᵥ v1 = 0 := by
    have hne : e k0 ≠ e k1 := by
      intro h
      have := e.injective h
      rw [Fin.ext_iff] at this
      simp only [k0, k1] at this
      omega
    have := horth (e k0) (e k1)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, if_neg hne] at this
    rw [dotProduct_comm]
    simpa using this
  have key : ∀ a b : ℝ, (a • v0 + b • v1) ⬝ᵥ (A *ᵥ (a • v0 + b • v1)) = a^2 * l0 + b^2 * l1 ∧
      (a • v0 + b • v1) ⬝ᵥ (a • v0 + b • v1) = a^2 + b^2 := by
    intro a b
    simp only [mulVec_add, mulVec_smul, hAv0, hAv1, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, h00, h11, h01, dotProduct_comm v1 v0, smul_eq_mul]
    constructor <;> ring
  by_cases hc : v0 ⬝ᵥ 1 = 0
  · refine ⟨v0, hc, by rw [h00]; norm_num, ?_⟩
    rw [hAv0, dotProduct_smul, h00, smul_eq_mul]
    linarith
  · refine ⟨(v1 ⬝ᵥ 1) • v0 + (-(v0 ⬝ᵥ 1)) • v1, ?_, ?_, ?_⟩
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    · rw [(key _ _).2]
      have : 0 < (-(v0 ⬝ᵥ 1))^2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (neg_ne_zero.mpr hc)))
      nlinarith [sq_nonneg (v1 ⬝ᵥ 1)]
    · rw [(key _ _).1, (key _ _).2]
      nlinarith [sq_nonneg (v1 ⬝ᵥ 1)]


section quad

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]



lemma deg_sum (G : ContPatrol.Multigraph V E) (F : V → ℝ) :
    ∑ v, (G.deg v : ℝ) * F v = ∑ e, (F (G.src e) + F (G.tgt e)) := by
  simp only [ContPatrol.Multigraph.deg, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v e => if G.tgt e = v then F v else 0)]
  simp [Finset.sum_ite_eq]

lemma adj_mulVec (G : ContPatrol.Multigraph V E) (f : V → ℝ) (u : V) :
    (adjacency G *ᵥ f) u = ∑ e, ((if G.tgt e = u then f (G.src e) else 0) +
      (if G.src e = u then f (G.tgt e) else 0)) := by
  classical
  simp only [adjacency, mulVec, dotProduct, Finset.sum_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v e => if G.src e = u ∧ G.tgt e = v then f v else 0)]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.tgt e = u
    · simp [h]
    · simp [h]
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.src e = u
    · simp [h]
    · simp [h]

lemma adj_quad (G : ContPatrol.Multigraph V E) (f : V → ℝ) :
    f ⬝ᵥ (adjacency G *ᵥ f) = ∑ e, 2 * (f (G.src e) * f (G.tgt e)) := by
  simp only [dotProduct, adj_mulVec, Finset.mul_sum, mul_add, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib]
  simp
  ring

lemma laplacian_quad (G : ContPatrol.Multigraph V E) (d : ℕ) (hd : 0 < d)
    (hregular : ∀ v, G.deg v = d) (f : V → ℝ) :
    f ⬝ᵥ (normalizedLaplacian G d *ᵥ f) =
      (d : ℝ)⁻¹ * ∑ e, (f (G.src e) - f (G.tgt e)) ^ 2 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : f ⬝ᵥ f = (d : ℝ)⁻¹ * ∑ e, (f (G.src e) ^ 2 + f (G.tgt e) ^ 2) := by
    rw [← deg_sum G (fun v => f v ^ 2)]
    simp only [hregular, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    field_simp
  simp only [normalizedLaplacian, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, adj_quad, h1, smul_eq_mul]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring


end quad

section comb

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

lemma cut_eq_sum (G : ContPatrol.Multigraph V E) (S : Finset V) :
    (undirectedCut G S : ℝ) = ∑ e, if (G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S)
      then (1 : ℝ) else 0 := by
  classical
  unfold undirectedCut
  rw [Finset.card_filter]
  push_cast
  rfl

lemma layer_cake (G : ContPatrol.Multigraph V E) (T : Finset V) (κ : ℝ)
    (hcut : ∀ S ⊆ T, S.Nonempty → κ * S.card ≤ undirectedCut G S) :
    ∀ k : ℕ, ∀ ψ : V → ℝ, (∀ v, 0 ≤ ψ v) → (∀ v, v ∉ T → ψ v = 0) →
      (Finset.univ.filter (fun v => ψ v ≠ 0)).card ≤ k →
      κ * ∑ v, ψ v ≤ ∑ e, |ψ (G.src e) - ψ (G.tgt e)| := by
  intro k
  induction k with
  | zero =>
    intro ψ hψ0 hψT hk
    have h0 : ∀ v, ψ v = 0 := by
      intro v
      by_contra h
      have hv : v ∈ Finset.univ.filter (fun v => ψ v ≠ 0) := by simp [h]
      have := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    simp [h0]
  | succ k ih =>
    intro ψ hψ0 hψT hk
    set S := Finset.univ.filter (fun v => ψ v ≠ 0) with hS
    have hmemS : ∀ v, v ∈ S ↔ ψ v ≠ 0 := by intro v; simp [hS]
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · have h0 : ∀ v, ψ v = 0 := by
        intro v
        by_contra h
        have hv : v ∈ S := (hmemS v).2 h
        rw [hSe] at hv
        simp at hv
      simp [h0]
    · obtain ⟨w, hwS, hwmin⟩ := S.exists_min_image ψ hSne
      set m := ψ w with hm_def
      have hm : 0 < m := lt_of_le_of_ne (hψ0 w) (Ne.symm ((hmemS w).1 hwS))
      set ψ' : V → ℝ := fun v => if v ∈ S then ψ v - m else 0 with hψ'
      have hψ'0 : ∀ v, 0 ≤ ψ' v := by
        intro v
        by_cases hv : v ∈ S
        · simp only [hψ', if_pos hv]
          linarith [hwmin v hv]
        · simp [hψ', hv]
      have hST : S ⊆ T := by
        intro v hv
        by_contra hvT
        exact (hmemS v).1 hv (hψT v hvT)
      have hψ'T : ∀ v, v ∉ T → ψ' v = 0 := by
        intro v hvT
        have hv : v ∉ S := fun h => hvT (hST h)
        simp [hψ', hv]
      have hsupp : (Finset.univ.filter (fun v => ψ' v ≠ 0)) ⊆ S.erase w := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        by_cases hvS : v ∈ S
        · refine Finset.mem_erase.mpr ⟨?_, hvS⟩
          rintro rfl
          apply hv
          simp [hψ', hvS, hm_def]
        · exfalso
          apply hv
          simp [hψ', hvS]
      have hcard : (Finset.univ.filter (fun v => ψ' v ≠ 0)).card ≤ k := by
        have h1 := Finset.card_le_card hsupp
        rw [Finset.card_erase_of_mem hwS] at h1
        omega
      have IH := ih ψ' hψ'0 hψ'T hcard
      have hcutS := hcut S hST hSne
      have hzero : ∀ v, v ∉ S → ψ v = 0 := by
        intro v hv
        by_contra h
        exact hv ((hmemS v).2 h)
      have hsum : ∑ v, ψ v = ∑ v, ψ' v + m * S.card := by
        have : ∀ v, ψ v = ψ' v + (if v ∈ S then m else 0) := by
          intro v
          by_cases hv : v ∈ S
          · simp [hψ', hv]
          · simp [hψ', hv, hzero v hv]
        rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter]
        simp [mul_comm]
      have hedge : ∑ e, |ψ (G.src e) - ψ (G.tgt e)| =
          ∑ e, |ψ' (G.src e) - ψ' (G.tgt e)| + m * undirectedCut G S := by
        rw [cut_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hs : G.src e ∈ S <;> by_cases ht : G.tgt e ∈ S
        · have hc : ¬((G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S)) := by tauto
          rw [if_neg hc]
          simp only [hψ', if_pos hs, if_pos ht]
          rw [show ψ (G.src e) - m - (ψ (G.tgt e) - m) = ψ (G.src e) - ψ (G.tgt e) by ring]
          ring
        · have hc : ((G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S)) :=
            Or.inl ⟨hs, ht⟩
          rw [if_pos hc]
          have h1 := hwmin _ hs
          simp only [hψ', if_pos hs, if_neg ht, hzero _ ht, sub_zero]
          rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
          ring
        · have hc : ((G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S)) :=
            Or.inr ⟨ht, hs⟩
          rw [if_pos hc]
          have h1 := hwmin _ ht
          simp only [hψ', if_neg hs, if_pos ht, hzero _ hs, zero_sub, abs_neg]
          rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
          ring
        · have hc : ¬((G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S)) := by tauto
          rw [if_neg hc]
          simp only [hψ', if_neg hs, if_neg ht, hzero _ hs, hzero _ ht]
          simp
      rw [hsum, hedge]
      have := mul_le_mul_of_nonneg_left hcutS hm.le
      nlinarith

lemma cs_step (G : ContPatrol.Multigraph V E) (d : ℕ) (hregular : ∀ v, G.deg v = d)
    (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) :
    (∑ e, |φ (G.src e) ^ 2 - φ (G.tgt e) ^ 2|) ^ 2 ≤
      (∑ e, (φ (G.src e) - φ (G.tgt e)) ^ 2) * (2 * d * ∑ v, φ v ^ 2) := by
  have h1 : ∀ e, |φ (G.src e) ^ 2 - φ (G.tgt e) ^ 2| =
      |φ (G.src e) - φ (G.tgt e)| * (φ (G.src e) + φ (G.tgt e)) := by
    intro e
    rw [show φ (G.src e) ^ 2 - φ (G.tgt e) ^ 2 =
      (φ (G.src e) - φ (G.tgt e)) * (φ (G.src e) + φ (G.tgt e)) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hφ _) (hφ _))]
  simp_rw [h1]
  have hdeg : ∑ v, (d : ℝ) * φ v ^ 2 = ∑ e, (φ (G.src e) ^ 2 + φ (G.tgt e) ^ 2) := by
    rw [← deg_sum G (fun v => φ v ^ 2)]
    simp [hregular]
  calc (∑ e, |φ (G.src e) - φ (G.tgt e)| * (φ (G.src e) + φ (G.tgt e))) ^ 2
      ≤ (∑ e, |φ (G.src e) - φ (G.tgt e)| ^ 2) * (∑ e, (φ (G.src e) + φ (G.tgt e)) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ e, (φ (G.src e) - φ (G.tgt e)) ^ 2) * (2 * d * ∑ v, φ v ^ 2) := by
        apply mul_le_mul (le_of_eq (by simp [sq_abs])) _
          (Finset.sum_nonneg (fun e _ => sq_nonneg _))
          (Finset.sum_nonneg (fun e _ => sq_nonneg _))
        calc ∑ e, (φ (G.src e) + φ (G.tgt e)) ^ 2
            ≤ ∑ e, 2 * (φ (G.src e) ^ 2 + φ (G.tgt e) ^ 2) :=
              Finset.sum_le_sum (fun e _ => by nlinarith [sq_nonneg (φ (G.src e) - φ (G.tgt e))])
          _ = 2 * ∑ v, (d : ℝ) * φ v ^ 2 := by rw [hdeg, Finset.mul_sum]
          _ = 2 * d * ∑ v, φ v ^ 2 := by rw [← Finset.mul_sum]; ring

lemma key_lemma (G : ContPatrol.Multigraph V E) (d : ℕ) (hd : 0 < d)
    (hregular : ∀ v, G.deg v = d) (h : ℝ) (hh : 0 ≤ h) (T : Finset V)
    (hcut : ∀ S ⊆ T, S.Nonempty → h * d * S.card ≤ undirectedCut G S)
    (φ : V → ℝ) (hφ0 : ∀ v, 0 ≤ φ v) (hφT : ∀ v, v ∉ T → φ v = 0) :
    h ^ 2 * d / 2 * ∑ v, φ v ^ 2 ≤ ∑ e, (φ (G.src e) - φ (G.tgt e)) ^ 2 := by
  have hA := layer_cake G T (h * d) hcut _ (fun v => φ v ^ 2) (fun v => sq_nonneg _)
    (by intro v hv; simp [hφT v hv]) le_rfl
  have hB := cs_step G d hregular φ hφ0
  set A := ∑ e, |φ (G.src e) ^ 2 - φ (G.tgt e) ^ 2| with hA_def
  set B := ∑ v, φ v ^ 2 with hB_def
  set Q := ∑ e, (φ (G.src e) - φ (G.tgt e)) ^ 2 with hQ_def
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun e _ => sq_nonneg _)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rcases hB0.eq_or_lt with hB0' | hBpos
  · rw [← hB0']
    simp only [mul_zero]
    exact hQ0
  · have h1 : 0 ≤ h * d * B := by positivity
    have h2 : (h * d * B) ^ 2 ≤ Q * (2 * d * B) := le_trans (pow_le_pow_left₀ h1 hA 2) hB
    have h3 : (h ^ 2 * d * B) * (d * B) ≤ (2 * Q) * (d * B) := by nlinarith
    have h4 : h ^ 2 * d * B ≤ 2 * Q := le_of_mul_le_mul_right h3 (by positivity)
    linarith

lemma exists_median (f : V → ℝ) [Nonempty V] :
    ∃ c : ℝ, 2 * (Finset.univ.filter (fun v => c < f v)).card ≤ Fintype.card V ∧
      2 * (Finset.univ.filter (fun v => f v < c)).card ≤ Fintype.card V := by
  set W := Finset.univ.filter
    (fun w => 2 * (Finset.univ.filter (fun v => f w < f v)).card ≤ Fintype.card V) with hW
  have hWne : W.Nonempty := by
    obtain ⟨w, -, hw⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
    refine ⟨w, ?_⟩
    simp only [hW, Finset.mem_filter, Finset.mem_univ, true_and]
    have : Finset.univ.filter (fun v => f w < f v) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact hw v (Finset.mem_univ v)
    rw [this]
    simp
  obtain ⟨w, hwW, hwmin⟩ := W.exists_min_image f hWne
  refine ⟨f w, (Finset.mem_filter.mp hwW).2, ?_⟩
  by_contra hcon
  push Not at hcon
  set L := Finset.univ.filter (fun v => f v < f w) with hL
  have hLne : L.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hcon
    simp at hcon
  obtain ⟨w', hw'L, hw'max⟩ := L.exists_max_image f hLne
  have hw'lt : f w' < f w := (Finset.mem_filter.mp hw'L).2
  have hsub : Finset.univ.filter (fun v => f w' < f v) ⊆ Finset.univ \ L := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hL, Finset.mem_filter, not_lt]
    by_contra h
    push Not at h
    have := hw'max v (by simp [hL, h])
    linarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hcard
  have hLle := Finset.card_le_univ L
  have hw'W : w' ∈ W := by
    simp only [hW, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have := hwmin w' hw'W
  linarith

end comb

end P2M_2374dc64

open P2M_2374dc64

theorem solution {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (G : ContPatrol.Multigraph V E) (d : ℕ)
    (hd : 0 < d) (hregular : ∀ v, G.deg v = d) :
    conductance G d ^ 2 / 2 ≤ secondSmallest (normalizedLaplacian G d) := by
  have hL : (normalizedLaplacian G d).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, normalizedLaplacian, Matrix.sub_apply, Matrix.smul_apply]
    congr 1
    · simp only [Matrix.one_apply, eq_comm]
    · congr 1
      unfold adjacency
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [add_comm]
  obtain ⟨f, hf1, hfpos, hfle⟩ := exists_test_vector _ hL hV
  rw [laplacian_quad G d hd hregular f] at hfle
  have hfsum : ∑ v, f v = 0 := by
    rw [← hf1]
    simp [dotProduct]
  have hff : f ⬝ᵥ f = ∑ v, f v ^ 2 := by
    simp [dotProduct, sq]
  rw [hff] at hfpos hfle
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hVne : Nonempty V := by
    rw [← Fintype.card_pos_iff]
    omega
  set h := conductance G d with hh_def
  have hset : ∀ S : Finset V, 1 ≤ S.card → 2 * S.card ≤ Fintype.card V →
      h ≤ (undirectedCut G S : ℝ) / (d * S.card) := by
    intro S hS1 hS2
    rw [hh_def]
    unfold conductance
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro x ⟨S', -, -, rfl⟩
      positivity
    · exact ⟨S, hS1, hS2, rfl⟩
  have hh0 : 0 ≤ h := by
    rw [hh_def]
    unfold conductance
    apply Real.sInf_nonneg
    rintro x ⟨S', -, -, rfl⟩
    positivity
  have hcut : ∀ T : Finset V, 2 * T.card ≤ Fintype.card V →
      ∀ S ⊆ T, S.Nonempty → h * d * S.card ≤ undirectedCut G S := by
    intro T hT S hST hS
    have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hS
    have hS2 : 2 * S.card ≤ Fintype.card V := le_trans (by
      have := Finset.card_le_card hST; omega) hT
    have := hset S hS1 hS2
    have hpos : (0:ℝ) < d * S.card := by
      have : (0:ℝ) < S.card := by exact_mod_cast hS1
      positivity
    rw [le_div_iff₀ hpos] at this
    linarith
  obtain ⟨c, hc1, hc2⟩ := exists_median f
  set gp : V → ℝ := fun v => max (f v - c) 0 with hgp
  set gm : V → ℝ := fun v => max (c - f v) 0 with hgm
  have kp := key_lemma G d hd hregular h hh0 _ (hcut _ hc1) gp (fun v => le_max_right _ _)
    (by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      simp only [hgp]
      exact max_eq_right (by linarith))
  have km := key_lemma G d hd hregular h hh0 _ (hcut _ hc2) gm (fun v => le_max_right _ _)
    (by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      simp only [hgm]
      exact max_eq_right (by linarith))
  have hedge : ∑ e, (gp (G.src e) - gp (G.tgt e)) ^ 2 + ∑ e, (gm (G.src e) - gm (G.tgt e)) ^ 2
      ≤ ∑ e, (f (G.src e) - f (G.tgt e)) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [hgp, hgm]
    rcases le_total 0 (f (G.src e) - c) with h1 | h1 <;>
    rcases le_total 0 (f (G.tgt e) - c) with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2, max_eq_right (by linarith : c - f (G.src e) ≤ 0),
        max_eq_right (by linarith : c - f (G.tgt e) ≤ 0)]
      nlinarith
    · rw [max_eq_left h1, max_eq_right h2, max_eq_right (by linarith : c - f (G.src e) ≤ 0),
        max_eq_left (by linarith : 0 ≤ c - f (G.tgt e))]
      nlinarith
    · rw [max_eq_right h1, max_eq_left h2, max_eq_left (by linarith : 0 ≤ c - f (G.src e)),
        max_eq_right (by linarith : c - f (G.tgt e) ≤ 0)]
      nlinarith
    · rw [max_eq_right h1, max_eq_right h2, max_eq_left (by linarith : 0 ≤ c - f (G.src e)),
        max_eq_left (by linarith : 0 ≤ c - f (G.tgt e))]
      nlinarith
  have hnorm : ∑ v, f v ^ 2 ≤ ∑ v, gp v ^ 2 + ∑ v, gm v ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ v, gp v ^ 2 + gm v ^ 2 = (f v - c) ^ 2 := by
      intro v
      simp only [hgp, hgm]
      rcases le_total 0 (f v - c) with h1 | h1
      · rw [max_eq_left h1, max_eq_right (by linarith : c - f v ≤ 0)]
        ring
      · rw [max_eq_right h1, max_eq_left (by linarith : 0 ≤ c - f v)]
        ring
    simp only [h1]
    have h2 : ∑ v, (f v - c) ^ 2 = ∑ v, f v ^ 2 - 2 * c * ∑ v, f v + Fintype.card V * c ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [show (Fintype.card V : ℝ) * c ^ 2 = ∑ _v : V, c ^ 2 by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [h2, hfsum]
    have : (0:ℝ) ≤ Fintype.card V * c ^ 2 := by positivity
    linarith
  -- combine
  have hmain : h ^ 2 * d / 2 * ∑ v, f v ^ 2 ≤ ∑ e, (f (G.src e) - f (G.tgt e)) ^ 2 := by
    have hk : (0:ℝ) ≤ h ^ 2 * d / 2 := by positivity
    calc h ^ 2 * d / 2 * ∑ v, f v ^ 2 ≤ h ^ 2 * d / 2 * (∑ v, gp v ^ 2 + ∑ v, gm v ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hk
      _ = h ^ 2 * d / 2 * ∑ v, gp v ^ 2 + h ^ 2 * d / 2 * ∑ v, gm v ^ 2 := by ring
      _ ≤ _ := by linarith
  have hsS : secondSmallest (normalizedLaplacian G d) =
      AlonMilman.PropertyT.lambda1 (normalizedLaplacian G d) := rfl
  rw [hsS]
  set lam := AlonMilman.PropertyT.lambda1 (normalizedLaplacian G (d : ℝ)) with hlam
  -- hfle : d⁻¹ * Q ≤ lam * B
  set Q := ∑ e, (f (G.src e) - f (G.tgt e)) ^ 2
  set B := ∑ v, f v ^ 2
  have h1 : Q ≤ d * (lam * B) := by
    have := mul_le_mul_of_nonneg_left hfle hd'.le
    rwa [← mul_assoc, mul_inv_cancel₀ hd'.ne', one_mul] at this
  have h2 : h ^ 2 * d / 2 * B ≤ d * (lam * B) := le_trans hmain h1
  have h3 : (h ^ 2 / 2) * (d * B) ≤ lam * (d * B) := by nlinarith
  exact le_of_mul_le_mul_right h3 (by positivity)
