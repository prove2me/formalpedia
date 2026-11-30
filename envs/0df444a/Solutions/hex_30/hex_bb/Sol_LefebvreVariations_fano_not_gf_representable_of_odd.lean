-- Prove2me | solution 1 for LefebvreVariations.fano_not_gf_representable_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:06:13.818411+00:00
-- url     : https://prove2.me/submissions/04a799aa-6eb2-49ca-a18b-8f523c163b6b

import Mathlib
import Definitions.hex_94.hex_0e.Def_TenChallenges_MatroidRepresentability

lemma fano_line_rel {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {v : Fin 7 → W}
    {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : LinearIndepOn K v {j, k})
    (hdep : ¬ LinearIndepOn K v {i, j, k}) : ∃ s t : K, v i = s • v j + t • v k := by
  rw [linearIndepOn_insert (by simp [hij, hik])] at hdep
  have hmem : v i ∈ Submodule.span K (v '' {j, k}) := by
    by_contra h; exact hdep ⟨hjk, h⟩
  rw [Set.image_pair, Submodule.mem_span_pair] at hmem
  obtain ⟨s, t, h⟩ := hmem
  exact ⟨s, t, h.symm⟩

lemma fano_pair_ne {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {v : Fin 7 → W}
    {i j : Fin 7} (hij : i ≠ j) (h : LinearIndepOn K v {i, j}) (c : K) : v j ≠ c • v i := by
  intro hc
  have := ((LinearIndepOn.pair_iff v hij).mp h c (-1) (by rw [hc]; module)).2
  exact one_ne_zero (neg_eq_zero.mp this)

lemma fano_ne_of_mem {s t : Set (Fin 7)} (x : Fin 7) (h : ¬ (x ∈ s ↔ x ∈ t)) : s ≠ t :=
  fun e => h (e ▸ Iff.rfl)

theorem solution (p m : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hm : 0 < m)
    (M : Matroid (Fin 7))
    (hI : ∀ I : Set (Fin 7), M.Indep I ↔
      I.encard ≤ 3 ∧ I ≠ {0, 1, 2} ∧ I ≠ {0, 3, 4} ∧ I ≠ {0, 5, 6} ∧ I ≠ {1, 3, 5} ∧
        I ≠ {1, 4, 6} ∧ I ≠ {2, 3, 6} ∧ I ≠ {2, 4, 5}) :
    ¬ IsGFRepresentable p m M := by
  rintro ⟨W, _, _, v, hv⟩
  set K := GaloisField p m
  have key : ∀ I, LinearIndepOn K v I ↔ (I.encard ≤ 3 ∧ I ≠ {0, 1, 2} ∧ I ≠ {0, 3, 4} ∧
      I ≠ {0, 5, 6} ∧ I ≠ {1, 3, 5} ∧ I ≠ {1, 4, 6} ∧ I ≠ {2, 3, 6} ∧ I ≠ {2, 4, 5}) :=
    fun I => (hv I).symm.trans (hI I)
  have enc3 : ∀ a b c : Fin 7, ({a, b, c} : Set (Fin 7)).encard ≤ 3 := by
    intro a b c
    refine (Set.encard_insert_le _ _).trans ?_
    refine (add_le_add (Set.encard_insert_le _ _) le_rfl).trans ?_
    simp; norm_num
  have enc2 : ∀ a b : Fin 7, ({a, b} : Set (Fin 7)).encard ≤ 3 := by
    intro a b
    refine (Set.encard_insert_le _ _).trans ?_
    simp; norm_num
  have ind3 : LinearIndepOn K v {0, 1, 3} := by
    refine (key _).2 ⟨enc3 _ _ _, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (refine fano_ne_of_mem 0 ?_; simp; done) | (refine fano_ne_of_mem 1 ?_; simp; done)
      | (refine fano_ne_of_mem 2 ?_; simp; done) | (refine fano_ne_of_mem 3 ?_; simp; done)
      | (refine fano_ne_of_mem 4 ?_; simp; done) | (refine fano_ne_of_mem 5 ?_; simp; done)
      | (refine fano_ne_of_mem 6 ?_; simp; done)
  have ind2 : ∀ a b : Fin 7, a ≠ b → LinearIndepOn K v {a, b} := by
    intro a b hab
    refine (key _).2 ⟨enc2 _ _, ?_⟩
    have hne : ∀ x y z : Fin 7, ({a, b} : Set (Fin 7)) ≠ {x, y, z} ∨ x = y ∨ x = z ∨ y = z := by
      intro x y z
      by_contra hc
      push_neg at hc
      obtain ⟨he, hxy, hxz, hyz⟩ := hc
      have h1 : x ∈ ({a, b} : Set (Fin 7)) := he ▸ (by simp)
      have h2 : y ∈ ({a, b} : Set (Fin 7)) := he ▸ (by simp)
      have h3 : z ∈ ({a, b} : Set (Fin 7)) := he ▸ (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
        simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rcases hne _ _ _ with h | h | h | h
      · exact h
      all_goals exact absurd h (by decide)
  have dep : ∀ I : Set (Fin 7), (I = {0, 1, 2} ∨ I = {0, 3, 4} ∨ I = {0, 5, 6} ∨ I = {1, 3, 5} ∨
      I = {1, 4, 6} ∨ I = {2, 3, 6} ∨ I = {2, 4, 5}) → ¬ LinearIndepOn K v I := by
    intro I hI' h
    obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := (key I).1 h
    rcases hI' with e | e | e | e | e | e | e <;> simp_all
  have seteq : ∀ a b c : Fin 7, ({a, b, c} : Set (Fin 7)) = {b, a, c} ∧
      ({a, b, c} : Set (Fin 7)) = {c, a, b} := by
    intro a b c
    constructor <;> ext x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  -- relations
  obtain ⟨x1, y1, r2⟩ := fano_line_rel (i := 2) (j := 0) (k := 1) (by decide) (by decide)
    (ind2 0 1 (by decide)) (by rw [← (seteq 0 1 2).2]; exact dep _ (Or.inl rfl))
  obtain ⟨x2, z2, r4⟩ := fano_line_rel (i := 4) (j := 0) (k := 3) (by decide) (by decide)
    (ind2 0 3 (by decide)) (by rw [← (seteq 0 3 4).2]; exact dep _ (by simp))
  obtain ⟨y3, z3, r5⟩ := fano_line_rel (i := 5) (j := 1) (k := 3) (by decide) (by decide)
    (ind2 1 3 (by decide)) (by rw [← (seteq 1 3 5).2]; exact dep _ (by simp))
  obtain ⟨p', q, r6a⟩ := fano_line_rel (i := 6) (j := 0) (k := 5) (by decide) (by decide)
    (ind2 0 5 (by decide)) (by rw [← (seteq 0 5 6).2]; exact dep _ (by simp))
  obtain ⟨r, s, r6b⟩ := fano_line_rel (i := 6) (j := 1) (k := 4) (by decide) (by decide)
    (ind2 1 4 (by decide)) (by rw [← (seteq 1 4 6).2]; exact dep _ (by simp))
  obtain ⟨t, u, r6c⟩ := fano_line_rel (i := 6) (j := 3) (k := 2) (by decide) (by decide)
    (ind2 3 2 (by decide)) (by
      rw [show ({6, 3, 2} : Set (Fin 7)) = {2, 3, 6} by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
      exact dep _ (by simp))
  obtain ⟨e, f, r245⟩ := fano_line_rel (i := 2) (j := 4) (k := 5) (by decide) (by decide)
    (ind2 4 5 (by decide)) (dep _ (by simp))
  -- basis coefficients
  have hB : ∀ α β γ : K, α • v 0 + β • v 1 + γ • v 3 = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
    intro α β γ h
    rw [linearIndepOn_insert (by decide)] at ind3
    obtain ⟨h13, hns⟩ := ind3
    have hα : α = 0 := by
      by_contra hα
      apply hns
      rw [Set.image_pair, Submodule.mem_span_pair]
      refine ⟨-(α⁻¹ * β), -(α⁻¹ * γ), ?_⟩
      have : v 0 = α⁻¹ • (α • v 0) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      rw [this, eq_neg_of_add_eq_zero_left (show α • v 0 + (β • v 1 + γ • v 3) = 0 by
        rw [← add_assoc]; exact h)]
      module
    subst hα
    have := (LinearIndepOn.pair_iff v (by decide)).mp h13 β γ (by simpa using h)
    exact ⟨rfl, this⟩
  have E1 := hB (p' - s * x2) (q * y3 - r) (q * z3 - s * z2) (by
    have h := r6a.symm.trans r6b; rw [r5, r4] at h; linear_combination (norm := module) h)
  have E2 := hB (p' - u * x1) (q * y3 - u * y1) (q * z3 - t) (by
    have h := r6a.symm.trans r6c; rw [r5, r2] at h; linear_combination (norm := module) h)
  have E3 := hB (x1 - e * x2) (y1 - f * y3) (-(e * z2 + f * z3)) (by
    have h := r2.symm.trans r245; rw [r5, r4] at h; linear_combination (norm := module) h)
  -- nonzero coefficients
  have hx2 : x2 ≠ 0 := by
    rintro rfl; exact fano_pair_ne (i := 3) (j := 4) (by decide) (ind2 3 4 (by decide)) z2
      (by rw [r4]; module)
  have hy3 : y3 ≠ 0 := by
    rintro rfl; exact fano_pair_ne (i := 3) (j := 5) (by decide) (ind2 3 5 (by decide)) z3
      (by rw [r5]; module)
  have hz3 : z3 ≠ 0 := by
    rintro rfl; exact fano_pair_ne (i := 1) (j := 5) (by decide) (ind2 1 5 (by decide)) y3
      (by rw [r5]; module)
  have hf : f ≠ 0 := by
    rintro rfl
    have hy1 : y1 = 0 := by linear_combination E3.2.1
    subst hy1
    exact fano_pair_ne (i := 0) (j := 2) (by decide) (ind2 0 2 (by decide)) x1
      (by rw [r2]; module)
  have hu : u ≠ 0 := by
    rintro rfl
    exact fano_pair_ne (i := 3) (j := 6) (by decide) (ind2 3 6 (by decide)) t
      (by rw [r6c]; module)
  have hs : s = u * e := mul_right_cancel₀ hx2 (by
    linear_combination E2.1 - E1.1 + u * E3.1)
  have hq : q = u * f := mul_right_cancel₀ hy3 (by
    linear_combination E2.2.1 + u * E3.2.1)
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff K p 2).mp h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this)
  have hfin : (2 : K) * (u * f * z3) = 0 := by
    linear_combination E1.2.2 - z3 * hq + z2 * hs - u * E3.2.2
  exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero hu hf) hz3) hfin
