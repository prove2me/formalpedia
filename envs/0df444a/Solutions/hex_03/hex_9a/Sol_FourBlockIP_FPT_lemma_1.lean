-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:20:25.691807+00:00
-- url     : https://prove2.me/submissions/1e3dac2f-27d4-4580-b778-474afd3375c5

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity
import Theorems.hex_76.hex_74.Thm_FourBlockIP_FPT_lemma_3

open scoped Pointwise

namespace L1Aux
open FourBlockIP.FPT

lemma cv_sub {m : ℕ} (x p : Fin m → ℤ) : castVec (x - p) = castVec x - castVec p := by
  funext j; simp [castVec]
lemma cv_add {m : ℕ} (x p : Fin m → ℤ) : castVec (x + p) = castVec x + castVec p := by
  funext j; simp [castVec]
lemma cv_neg {m : ℕ} (x : Fin m → ℤ) : castVec (-x) = - castVec x := by
  funext j; simp [castVec]
lemma cv_zero {m : ℕ} : castVec (0 : Fin m → ℤ) = 0 := by
  funext j; simp [castVec]
lemma cv_nsmul {m : ℕ} (k : ℕ) (x : Fin m → ℤ) : castVec (k • x) = (k:ℝ) • castVec x := by
  funext j; simp [castVec]
lemma cv_inj {m : ℕ} : Function.Injective (castVec : (Fin m → ℤ) → Fin m → ℝ) := by
  intro a b h; funext j; have := congrFun h j; simpa [castVec] using this
lemma vsum_apply {m : ℕ} {ι : Type} (t : Finset ι) (β : ι → ℝ) (zz : ι → Fin m → ℤ) (j : Fin m) :
    (∑ i ∈ t, β i • castVec (zz i)) j = ∑ i ∈ t, β i * (zz i j : ℝ) := by
  simp [Finset.sum_apply, castVec]

/-- componentwise representation of `x` as `k` times a convex combination of the `zz i`. -/
def Rep {m : ℕ} {ι : Type} (t : Finset ι) (k : ℕ) (zz : ι → Fin m → ℤ) (x : Fin m → ℤ)
    (β : ι → ℝ) : Prop :=
  (∀ i ∈ t, 0 ≤ β i) ∧ ∑ i ∈ t, β i = 1 ∧ ∀ j, (x j : ℝ) = k * ∑ i ∈ t, β i * (zz i j : ℝ)

noncomputable def betaOf {m : ℕ} {ι : Type} (t : Finset ι) (k : ℕ) (zz : ι → Fin m → ℤ)
    (x : Fin m → ℤ) : ι → ℝ := by
  classical
  exact if h : ∃ β, Rep t k zz x β then h.choose else 0

lemma betaOf_spec {m : ℕ} {ι : Type} (t : Finset ι) (k : ℕ) (zz : ι → Fin m → ℤ)
    (x : Fin m → ℤ) (β : ι → ℝ) (h : Rep t k zz x β) : Rep t k zz x (betaOf t k zz x) := by
  have hex : ∃ β, Rep t k zz x β := ⟨β, h⟩
  unfold betaOf
  rw [dif_pos hex]
  exact hex.choose_spec

lemma rep_vec {m : ℕ} {ι : Type} (t : Finset ι) (k : ℕ) (zz : ι → Fin m → ℤ)
    (x : Fin m → ℤ) (β : ι → ℝ) (h : ∀ j, (x j : ℝ) = k * ∑ i ∈ t, β i * (zz i j : ℝ)) :
    castVec x = (k:ℝ) • ∑ i ∈ t, β i • castVec (zz i) := by
  funext j
  rw [Pi.smul_apply, vsum_apply, smul_eq_mul]
  simpa [castVec] using h j

lemma ereal_le_of_eps {x : EReal} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((r + ε : ℝ) : EReal)) : x ≤ (r : EReal) := by
  by_contra hc
  push Not at hc
  obtain ⟨s, hrs, hsx⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hrs' : r < s := by exact_mod_cast hrs
  have := h (s - r) (by linarith)
  rw [show r + (s - r) = s by ring] at this
  exact absurd this (not_le.2 hsx)

/-- Reduction to affinely independent supports (Carathéodory with cost). -/
theorem reduce_aff {m : ℕ} {ι : Type} (S : Submodule ℝ (Fin m → ℝ)) (zz : ι → Fin m → ℤ)
    (cost : ι → ℝ) (y : Fin m → ℝ) (R : ℝ)
    (hA2 : ∀ (t : Finset ι) (w : ι → ℝ), (∀ i ∈ t, 0 ≤ w i) → ∑ i ∈ t, w i = 1 →
      y = ∑ i ∈ t, w i • castVec (zz i) → (∀ i ∈ t, castVec (zz i) ∈ S) →
      (∀ μ : ι → ℝ, ∑ i ∈ t, μ i = 0 → ∑ i ∈ t, μ i • castVec (zz i) = 0 → ∀ i ∈ t, μ i = 0) →
      R ≤ ∑ i ∈ t, w i * cost i) :
    ∀ (t : Finset ι) (w : ι → ℝ), (∀ i ∈ t, 0 ≤ w i) → ∑ i ∈ t, w i = 1 →
      y = ∑ i ∈ t, w i • castVec (zz i) → (∀ i ∈ t, castVec (zz i) ∈ S) →
      R ≤ ∑ i ∈ t, w i * cost i := by
  classical
  intro t
  induction t using Finset.strongInduction with
  | H t ih =>
  intro w hw0 hw1 hy hS
  by_cases hU : ∀ μ : ι → ℝ, ∑ i ∈ t, μ i = 0 → ∑ i ∈ t, μ i • castVec (zz i) = 0 →
      ∀ i ∈ t, μ i = 0
  · exact hA2 t w hw0 hw1 hy hS hU
  push Not at hU
  obtain ⟨μ0, hμs, hμv, j, hj, hμj⟩ := hU
  have negex : ∀ ν : ι → ℝ, ∑ i ∈ t, ν i = 0 → ν j ≠ 0 → ∃ i ∈ t, ν i < 0 := by
    intro ν hs hj'
    by_contra hcon
    push Not at hcon
    exact hj' ((Finset.sum_eq_zero_iff_of_nonneg hcon).1 hs j hj)
  obtain ⟨μ, hs, hv, hneg, hcost⟩ : ∃ μ : ι → ℝ, ∑ i ∈ t, μ i = 0 ∧
      ∑ i ∈ t, μ i • castVec (zz i) = 0 ∧ (∃ i ∈ t, μ i < 0) ∧ ∑ i ∈ t, μ i * cost i ≤ 0 := by
    by_cases hδ : ∑ i ∈ t, μ0 i * cost i ≤ 0
    · exact ⟨μ0, hμs, hμv, negex μ0 hμs hμj, hδ⟩
    · have h1 : ∑ i ∈ t, (fun i => -μ0 i) i = 0 := by simp [Finset.sum_neg_distrib, hμs]
      refine ⟨fun i => -μ0 i, h1, by simp [neg_smul, Finset.sum_neg_distrib, hμv],
        negex _ h1 (by simpa using hμj), ?_⟩
      simp only [neg_mul, Finset.sum_neg_distrib]; linarith
  obtain ⟨i0, hi0t, hi0neg⟩ := hneg
  obtain ⟨j0, hj0N, hj0min⟩ := (t.filter (fun i => μ i < 0)).exists_min_image
    (fun i => w i / (-μ i)) ⟨i0, by simp [hi0t, hi0neg]⟩
  rw [Finset.mem_filter] at hj0N
  set s := w j0 / (-μ j0) with hsdef
  have hpos0 : 0 < -μ j0 := by linarith [hj0N.2]
  have hs0 : 0 ≤ s := div_nonneg (hw0 j0 hj0N.1) hpos0.le
  set w' : ι → ℝ := fun i => w i + s * μ i with hw'def
  have hw'j0 : w' j0 = 0 := by
    have hne : μ j0 ≠ 0 := by linarith [hj0N.2]
    simp only [hw'def, hsdef, div_neg, neg_mul, div_mul_cancel₀ _ hne]
    ring
  have hw'0 : ∀ i ∈ t, 0 ≤ w' i := by
    intro i hi
    by_cases hμi : μ i < 0
    · have h := hj0min i (by simp [hi, hμi])
      have hpos : 0 < -μ i := by linarith
      rw [le_div_iff₀ hpos] at h
      simp only [hw'def]; nlinarith
    · push Not at hμi
      simp only [hw'def]; nlinarith [mul_nonneg hs0 hμi, hw0 i hi]
  have hsub : t.erase j0 ⊂ t := Finset.erase_ssubset hj0N.1
  have e1 : ∑ i ∈ t.erase j0, w' i = 1 := by
    rw [Finset.sum_erase _ hw'j0]
    simp only [hw'def, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hw1]; ring
  have e2 : y = ∑ i ∈ t.erase j0, w' i • castVec (zz i) := by
    rw [Finset.sum_erase _ (by simp [hw'j0])]
    simp only [hw'def, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hv,
      smul_zero, add_zero]
    exact hy
  have e3 : ∑ i ∈ t.erase j0, w' i * cost i ≤ ∑ i ∈ t, w i * cost i := by
    rw [Finset.sum_erase _ (by simp [hw'j0])]
    simp only [hw'def, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 hcost]
  exact (ih _ hsub w' (fun i hi => hw'0 i (Finset.mem_of_mem_erase hi)) e1 e2
    (fun i hi => hS i (Finset.mem_of_mem_erase hi))).trans e3


/-- Affinely independent case: discrete maximum principle plus Lemma 3. -/
theorem stepA2 {m : ℕ} (f : (Fin m → ℤ) → ℝ) (hf : IntMidpointConvex f) (k : ℕ) (hk : k ≠ 0)
    (S : Submodule ℝ (Fin m → ℝ)) (hd : 2 * Module.finrank ℝ S ≤ k)
    {ι : Type} (t : Finset ι) (w : ι → ℝ) (zz : ι → Fin m → ℤ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hS : ∀ i ∈ t, castVec (zz i) ∈ S)
    (z : Fin m → ℤ) (hz : castVec z = ∑ i ∈ t, w i • castVec (zz i))
    (hU : ∀ μ : ι → ℝ, ∑ i ∈ t, μ i = 0 → ∑ i ∈ t, μ i • castVec (zz i) = 0 → ∀ i ∈ t, μ i = 0) :
    f (k • z) ≤ ∑ i ∈ t, w i * f (k • zz i) := by
  classical
  set c : ι → ℝ := fun i => f (k • zz i) with hc
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  -- uniqueness of representations
  have uniq : ∀ x β β', Rep t k zz x β → Rep t k zz x β' → ∀ i ∈ t, β i = β' i := by
    intro x β β' h1 h2 i hi
    have hsum : ∑ i ∈ t, (β i - β' i) = 0 := by
      rw [Finset.sum_sub_distrib, h1.2.1, h2.2.1, sub_self]
    have hv : ∑ i ∈ t, (β i - β' i) • castVec (zz i) = 0 := by
      funext j
      rw [vsum_apply, Pi.zero_apply]
      have e := (h1.2.2 j).symm.trans (h2.2.2 j)
      have e2 : ∑ i ∈ t, β i * (zz i j : ℝ) = ∑ i ∈ t, β' i * (zz i j : ℝ) :=
        mul_left_cancel₀ hkR e
      simp only [sub_mul, Finset.sum_sub_distrib, e2, sub_self]
    have := hU (fun i => β i - β' i) hsum hv i hi
    linarith
  -- the polytope
  set A : Set (Fin m → ℝ) := castVec '' (↑(t.image zz) : Set (Fin m → ℤ)) with hA
  set P : Set (Fin m → ℝ) := convexHull ℝ A with hP
  have hAmem : ∀ i ∈ t, castVec (zz i) ∈ A := fun i hi =>
    ⟨zz i, Finset.mem_coe.2 (Finset.mem_image_of_mem zz hi), rfl⟩
  have hPrep : P ⊆ {y | ∃ β : ι → ℝ, (∀ i ∈ t, 0 ≤ β i) ∧ ∑ i ∈ t, β i = 1 ∧
      y = ∑ i ∈ t, β i • castVec (zz i)} := by
    refine convexHull_min ?_ ?_
    · rintro y ⟨u, hu, rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu
      obtain ⟨i, hi, rfl⟩ := hu
      refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
      · intro j _; dsimp only; split_ifs <;> norm_num
      · simp [hi]
      · simp [ite_smul, hi]
    · intro y1 h1 y2 h2 a b ha hb hab
      obtain ⟨β1, h10, h11, rfl⟩ := h1
      obtain ⟨β2, h20, h21, rfl⟩ := h2
      refine ⟨fun i => a * β1 i + b * β2 i, ?_, ?_, ?_⟩
      · intro i hi; have := h10 i hi; have := h20 i hi; positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h11, h21]; linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hKrep : ∀ x : Fin m → ℤ, castVec x ∈ (k:ℝ) • P → ∃ β, Rep t k zz x β := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_smul_set.mp hx
    obtain ⟨β, h0, h1, rfl⟩ := hPrep hy
    refine ⟨β, h0, h1, fun j => ?_⟩
    have := congrFun hxy j
    rw [Pi.smul_apply, vsum_apply, smul_eq_mul] at this
    simpa [castVec] using this.symm
  have hRepK : ∀ x β, Rep t k zz x β → castVec x ∈ (k:ℝ) • P := by
    intro x β h
    rw [rep_vec t k zz x β h.2.2]
    apply Set.smul_mem_smul_set
    exact (convex_convexHull ℝ A).sum_mem h.1 h.2.1 (fun i hi => subset_convexHull ℝ A (hAmem i hi))
  -- dimension
  have hPS : P ⊆ (S : Set (Fin m → ℝ)) := by
    refine convexHull_min ?_ S.convex
    rintro y ⟨u, hu, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    exact hS i hi
  have hdim : 2 * affDim P ≤ k := by
    have hle : vectorSpan ℝ P ≤ S := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨a, ha, b, hb, rfl⟩
      exact S.sub_mem (hPS ha) (hPS hb)
    have := Submodule.finrank_mono hle
    unfold affDim; omega
  -- finiteness of the lattice points
  set B : Fin m → ℤ := fun j => (k:ℤ) * ∑ i ∈ t, |zz i j| with hB
  have hbound : ∀ x β, Rep t k zz x β → ∀ j, |x j| ≤ B j := by
    intro x β h j
    have hj := h.2.2 j
    have hβle : ∀ i ∈ t, β i ≤ 1 := fun i hi => by
      rw [← h.2.1]; exact Finset.single_le_sum h.1 hi
    have : |(x j : ℝ)| ≤ (k:ℝ) * ∑ i ∈ t, |(zz i j : ℝ)| := by
      rw [hj, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_of_nonneg (h.1 i hi)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hβle i hi)
    simp only [hB]
    exact_mod_cast this
  set box : Finset (Fin m → ℤ) := Fintype.piFinset (fun j => Finset.Icc (-(B j)) (B j))
  set L : Finset (Fin m → ℤ) := box.filter (fun x => ∃ β, Rep t k zz x β) with hL
  have hmemL : ∀ x β, Rep t k zz x β → x ∈ L := by
    intro x β h
    rw [hL, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun j => Finset.mem_Icc.2 (abs_le.1 (hbound x β h j)), β, h⟩
  have hLrep : ∀ x ∈ L, ∃ β, Rep t k zz x β := fun x hx => (Finset.mem_filter.1 hx).2
  -- the function G
  set G : (Fin m → ℤ) → ℝ := fun x => f x - ∑ i ∈ t, betaOf t k zz x i * c i with hGdef
  have hG : ∀ x β, Rep t k zz x β → G x = f x - ∑ i ∈ t, β i * c i := by
    intro x β h
    have := uniq x _ _ (betaOf_spec t k zz x β h) h
    simp only [hGdef]
    rw [Finset.sum_congr rfl fun i hi => by rw [this i hi]]
  have hmid : ∀ x p β1 β2, Rep t k zz (x - p) β1 → Rep t k zz (x + p) β2 →
      G x ≤ (G (x - p) + G (x + p)) / 2 := by
    intro x p β1 β2 h1 h2
    have h3 : Rep t k zz x (fun i => (β1 i + β2 i) / 2) := by
      refine ⟨fun i hi => by have := h1.1 i hi; have := h2.1 i hi; positivity, ?_, ?_⟩
      · rw [← Finset.sum_div, Finset.sum_add_distrib, h1.2.1, h2.2.1]; norm_num
      · intro j
        have e1 := h1.2.2 j
        have e2 := h2.2.2 j
        simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add] at e1 e2
        have : ∑ i ∈ t, (β1 i + β2 i) / 2 * (zz i j : ℝ) =
            (∑ i ∈ t, β1 i * (zz i j : ℝ) + ∑ i ∈ t, β2 i * (zz i j : ℝ)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; linarith
    rw [hG x _ h3, hG _ _ h1, hG _ _ h2]
    have hsum : ∑ i ∈ t, (β1 i + β2 i) / 2 * c i =
        (∑ i ∈ t, β1 i * c i + ∑ i ∈ t, β2 i * c i) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have := hf x p
    linarith
  -- representations of special points
  have hrepz : Rep t k zz (k • z) w := by
    refine ⟨hw0, hw1, fun j => ?_⟩
    have := congrFun hz j
    rw [vsum_apply] at this
    simp only [castVec] at this
    simp [this]
  have hrepv : ∀ i ∈ t, Rep t k zz (k • zz i) (fun j => if j = i then 1 else 0) := by
    intro i hi
    refine ⟨fun j _ => by dsimp only; split_ifs <;> norm_num, by simp [hi], fun j => ?_⟩
    simp [hi]
  have hGv : ∀ i ∈ t, G (k • zz i) = 0 := by
    intro i hi
    rw [hG _ _ (hrepv i hi)]
    simp [hi, hc]
  -- maximum principle
  obtain ⟨x0, hx0, hmax⟩ := L.exists_max_image G ⟨k • z, hmemL _ _ hrepz⟩
  set N : (Fin m → ℤ) → ℤ := fun x => ∑ j, (x j) ^ 2 with hN
  obtain ⟨xs, hxs, hNmax⟩ := (L.filter (fun x => G x = G x0)).exists_max_image N
    ⟨x0, Finset.mem_filter.2 ⟨hx0, rfl⟩⟩
  rw [Finset.mem_filter] at hxs
  have hvert : IsVertex (castVec xs) ((k:ℝ) • P) := by
    by_contra hnv
    obtain ⟨β0, h0⟩ := hLrep xs hxs.1
    obtain ⟨p, hp0, hm, hpl⟩ :=
      FourBlockIP.FPT.lemma_3 P k xs ⟨t.image zz, rfl⟩ hdim (hRepK xs β0 h0) hnv
    obtain ⟨β1, h1⟩ := hKrep _ hm
    obtain ⟨β2, h2⟩ := hKrep _ hpl
    have g1 := hmax _ (hmemL _ _ h1)
    have g2 := hmax _ (hmemL _ _ h2)
    have gm := hmid xs p β1 β2 h1 h2
    have e1 : G (xs - p) = G x0 := by linarith [hxs.2]
    have e2 : G (xs + p) = G x0 := by linarith [hxs.2]
    have n1 := hNmax _ (Finset.mem_filter.2 ⟨hmemL _ _ h1, e1⟩)
    have n2 := hNmax _ (Finset.mem_filter.2 ⟨hmemL _ _ h2, e2⟩)
    have hid : N (xs + p) + N (xs - p) = 2 * N xs + 2 * N p := by
      simp only [hN, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hp0
    have hpj : 0 < (p j) ^ 2 := by
      have : p j ≠ 0 := hj
      positivity
    have hNp : (p j) ^ 2 ≤ N p :=
      Finset.single_le_sum (f := fun j => (p j) ^ 2) (fun j _ => sq_nonneg (p j)) (Finset.mem_univ j)
    linarith
  -- the vertex is one of the k • zz i
  have hext : castVec xs ∈ (k:ℝ) • A := by
    have h : castVec xs ∈ (convexHull ℝ ((k:ℝ) • A)).extremePoints ℝ := by
      rw [convexHull_smul]; exact hvert
    exact extremePoints_convexHull_subset h
  obtain ⟨y, hyA, hyx⟩ := Set.mem_smul_set.mp hext
  obtain ⟨u, hu, rfl⟩ := hyA
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  have hxsv : xs = k • zz i := cv_inj (by rw [cv_nsmul]; exact hyx.symm)
  have hG0 : G x0 = 0 := by rw [← hxs.2, hxsv, hGv i hi]
  have hz0 := hmax _ (hmemL _ _ hrepz)
  rw [hG _ _ hrepz, hG0] at hz0
  simp only [hc] at hz0
  linarith

end L1Aux

namespace L1Aux
open FourBlockIP.FPT

theorem stepA {m : ℕ} (f : (Fin m → ℤ) → ℝ) (hf : IntMidpointConvex f) (k : ℕ)
    (S : Submodule ℝ (Fin m → ℝ)) (hd : 2 * Module.finrank ℝ S ≤ k)
    {ι : Type} (t : Finset ι) (w : ι → ℝ) (zz : ι → Fin m → ℤ) (z : Fin m → ℤ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hS : ∀ i ∈ t, castVec (zz i) ∈ S)
    (hz : castVec z = ∑ i ∈ t, w i • castVec (zz i)) :
    f (k • z) ≤ ∑ i ∈ t, w i * f (k • zz i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_smul]; rw [← Finset.sum_mul, hw1, one_mul]
  · exact reduce_aff S zz (fun i => f (k • zz i)) (castVec z) (f (k • z))
      (fun t w h0 h1 hy hS hU => stepA2 f hf k hk.ne' S hd t w zz h0 h1 hS z hy hU)
      t w hw0 hw1 hz hS

noncomputable def envF {m : ℕ} (C : Set ((Fin m → ℝ) × ℝ)) (y : Fin m → ℝ) : EReal :=
  sInf {e : EReal | ∃ s : ℝ, (y, s) ∈ C ∧ e = (s : EReal)}

end L1Aux

open FourBlockIP.FPT L1Aux in
theorem solution {m : ℕ} (f : (Fin m → ℤ) → ℝ) (k : ℕ)
    (S : Submodule ℝ (Fin m → ℝ)) (hf : IntMidpointConvex f)
    (hd : 2 * Module.finrank ℝ S ≤ k) :
    ConvexExtensibleOn (fun z => (f (k • z) : EReal)) {z | castVec z ∈ S} := by
  classical
  set E : Set ((Fin m → ℝ) × ℝ) := {q | ∃ z : Fin m → ℤ, castVec z ∈ S ∧ q.1 = castVec z ∧
    f (k • z) ≤ q.2} with hE
  set C := convexHull ℝ E with hC
  have KL : ∀ q ∈ C, ∀ z : Fin m → ℤ, castVec z = q.1 → f (k • z) ≤ q.2 := by
    intro q hq z hz
    rw [hC, convexHull_eq] at hq
    obtain ⟨ι, t, w, pts, hw0, hw1, hpts, rfl⟩ := hq
    have hpts' : ∀ i ∈ t, ∃ z : Fin m → ℤ, castVec z ∈ S ∧ (pts i).1 = castVec z ∧
        f (k • z) ≤ (pts i).2 := hpts
    choose! zz hzzS hzz1 hzz2 using hpts'
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hz ⊢
    have h1 : (∑ i ∈ t, w i • pts i).1 = ∑ i ∈ t, w i • castVec (zz i) := by
      rw [Prod.fst_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [Prod.smul_fst, hzz1 i hi]
    have h2 : (∑ i ∈ t, w i • pts i).2 = ∑ i ∈ t, w i * (pts i).2 := by
      rw [Prod.snd_sum]; simp [Prod.smul_snd]
    rw [h2]
    exact (stepA f hf k S hd t w zz z hw0 hw1 hzzS (hz.trans h1)).trans
      (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hzz2 i hi) (hw0 i hi))
  refine ⟨envF C, ?_, ?_, ?_⟩
  · intro y
    by_cases hne : ∃ s : ℝ, (y, s) ∈ C
    · obtain ⟨s0, hs0⟩ := hne
      obtain ⟨s', hs'⟩ : ∃ s' : ℝ, (-y, s') ∈ C := by
        have hs0' := hs0
        rw [hC, convexHull_eq] at hs0'
        obtain ⟨ι, t, w, pts, hw0, hw1, hpts, hcm⟩ := hs0'
        have hpts' : ∀ i ∈ t, ∃ z : Fin m → ℤ, castVec z ∈ S ∧ (pts i).1 = castVec z ∧
            f (k • z) ≤ (pts i).2 := hpts
        choose! zz hzzS hzz1 hzz2 using hpts'
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
        have hy : y = ∑ i ∈ t, w i • castVec (zz i) := by
          have := congrArg Prod.fst hcm
          rw [Prod.fst_sum] at this
          dsimp only at this
          rw [← this]
          exact Finset.sum_congr rfl fun i hi => by rw [Prod.smul_fst, hzz1 i hi]
        refine ⟨∑ i ∈ t, w i * f (k • (-zz i)), ?_⟩
        have heq : ((-y, ∑ i ∈ t, w i * f (k • (-zz i))) : (Fin m → ℝ) × ℝ) =
            ∑ i ∈ t, w i • ((castVec (-zz i), f (k • (-zz i))) : (Fin m → ℝ) × ℝ) := by
          refine Prod.ext ?_ ?_
          · rw [Prod.fst_sum, hy, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by simp [cv_neg]
          · rw [Prod.snd_sum]; simp
        rw [heq]
        exact (convex_convexHull ℝ E).sum_mem hw0 hw1 (fun i hi => subset_convexHull ℝ E
          ⟨-zz i, by rw [cv_neg]; exact S.neg_mem (hzzS i hi), rfl, le_rfl⟩)
      have hlb : ∀ s : ℝ, (y, s) ∈ C → 2 * f 0 - s' ≤ s := by
        intro s hs
        have hmid : ((1/2:ℝ) • (y, s) + (1/2:ℝ) • (-y, s')) ∈ C :=
          (convex_convexHull ℝ E) hs hs' (by norm_num) (by norm_num) (by norm_num)
        have := KL _ hmid 0 (by simp [cv_zero])
        simp at this
        linarith
      have hle : ((2 * f 0 - s' : ℝ) : EReal) ≤ envF C y := by
        apply le_sInf
        rintro e ⟨s, hs, rfl⟩
        exact_mod_cast hlb s hs
      intro hbot
      rw [hbot] at hle
      exact absurd hle (not_le.2 (EReal.bot_lt_coe _))
    · have : envF C y = ⊤ := by
        have hempty : {e : EReal | ∃ s : ℝ, (y, s) ∈ C ∧ e = (s : EReal)} = ∅ :=
          Set.eq_empty_of_forall_notMem (by rintro e ⟨s, hs, rfl⟩; exact hne ⟨s, hs⟩)
        unfold envF
        rw [hempty, sInf_empty]
      rw [this]; exact ne_of_gt bot_lt_top
  · intro q1 hq1 q2 hq2 a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hq1 hq2 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    apply ereal_le_of_eps
    intro ε hε
    have h1 : envF C q1.1 < ((q1.2 + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hq1 (by exact_mod_cast (by linarith : q1.2 < q1.2 + ε))
    have h2 : envF C q2.1 < ((q2.2 + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hq2 (by exact_mod_cast (by linarith : q2.2 < q2.2 + ε))
    obtain ⟨e1, ⟨s1, hs1, rfl⟩, hlt1⟩ := sInf_lt_iff.1 h1
    obtain ⟨e2, ⟨s2, hs2, rfl⟩, hlt2⟩ := sInf_lt_iff.1 h2
    have r1 : s1 < q1.2 + ε := by exact_mod_cast hlt1
    have r2 : s2 < q2.2 + ε := by exact_mod_cast hlt2
    have hmem : (a • q1.1 + b • q2.1, a * s1 + b * s2) ∈ C := by
      have := (convex_convexHull ℝ E) hs1 hs2 ha hb hab
      simpa using this
    calc envF C (a • q1.1 + b • q2.1) ≤ ((a * s1 + b * s2 : ℝ) : EReal) := sInf_le ⟨_, hmem, rfl⟩
      _ ≤ ((a * q1.2 + b * q2.2 + ε : ℝ) : EReal) := by
        have : a * s1 + b * s2 ≤ a * q1.2 + b * q2.2 + ε := by
          nlinarith [mul_le_mul_of_nonneg_left r1.le ha, mul_le_mul_of_nonneg_left r2.le hb]
        exact_mod_cast this
  · intro z hz
    show envF C (castVec z) = ((f (k • z) : ℝ) : EReal)
    apply le_antisymm
    · apply sInf_le
      exact ⟨f (k • z), subset_convexHull ℝ E ⟨z, hz, rfl, le_rfl⟩, rfl⟩
    · apply le_sInf
      rintro e ⟨s, hs, rfl⟩
      exact_mod_cast KL _ hs z rfl
