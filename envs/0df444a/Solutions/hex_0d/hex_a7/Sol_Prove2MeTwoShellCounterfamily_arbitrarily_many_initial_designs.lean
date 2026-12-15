-- Prove2me | solution 1 for Prove2MeTwoShellCounterfamily.arbitrarily_many_initial_designs
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:59:32.579381+00:00
-- url     : https://prove2.me/submissions/7bdc4b7d-f88f-4e5c-a5cc-98a6e2037f70

import Definitions.hex_30.hex_74.Def_Prove2MeTwoShellCounterfamily
open Prove2MeTwoShellCounterfamily
open scoped BigOperators

lemma p2m_sq_le_sum {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : x i ^ 2 ≤ ∑ l, x l ^ 2 :=
  Finset.single_le_sum (f := fun l => x l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma p2m_shell_finite (n r : ℕ) : (shell n r).Finite := by
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(r:ℤ)) r)
    (fun _ => Set.finite_Icc _ _))
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have h1 := p2m_sq_le_sum x i
  rw [hx.2] at h1
  constructor <;> nlinarith

lemma p2m_coset_bound {m : ℕ} (x : Fin (m+1) → ℤ)
    (h : ∀ i : Fin (m+1), if i.val = 0 then Even (x i) else Odd (x i)) :
    x 0 ^ 2 + m ≤ ∑ l, x l ^ 2 := by
  rw [Fin.sum_univ_succ]
  have hl1 : ∀ l : Fin m, (1:ℤ) ≤ x l.succ ^ 2 := by
    intro l
    have hl := h l.succ
    simp only [Fin.val_succ, Nat.add_one_ne_zero, if_false] at hl
    obtain ⟨t, ht⟩ := hl
    have : x l.succ ≥ 1 ∨ x l.succ ≤ -1 := by omega
    rcases this with h' | h' <;> nlinarith
  have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun l _ => hl1 l)
  simp at this
  linarith

lemma p2m_four_dvd {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, Even (x i)) : (4:ℤ) ∣ ∑ l, x l ^ 2 := by
  apply Finset.dvd_sum
  intro l _
  obtain ⟨m, hm⟩ := h l
  exact ⟨m^2, by rw [hm]; ring⟩

lemma p2m_even_of_small {k r : ℕ} (x : Fin (4*k+2) → ℤ) (hx : x ∈ shell (4*k+2) r)
    (hr : r < 4*k+1) : ∀ i, Even (x i) := by
  rcases hx.1 with h | h
  · exact h
  · have := p2m_coset_bound (m := 4*k+1) x h
    have h2 := hx.2
    push_cast at this h2
    nlinarith [sq_nonneg (x 0)]

def p2mFlip {n : ℕ} (i : Fin n) (x : Fin n → ℤ) : Fin n → ℤ := fun l => if l = i then -x l else x l
def p2mSwp {n : ℕ} (i j : Fin n) (x : Fin n → ℤ) : Fin n → ℤ := fun l => x (Equiv.swap i j l)

lemma p2m_design_of {n r : ℕ} (S : Finset (Fin n → ℤ)) (hS : shell n r = ↑S) (hne : S.Nonempty)
    (hflip : ∀ i, ∀ x ∈ S, p2mFlip i x ∈ S) (hswp : ∀ i j, ∀ x ∈ S, p2mSwp i j x ∈ S)
    (hnorm : ∀ x ∈ S, ∑ l, x l ^ 2 = (r:ℤ)) : IsDesign n r := by
  have hsum : ∀ f : (Fin n → ℤ) → ℤ, ∑' x : shell n r, f x.val = ∑ x ∈ S, f x := by
    intro f; rw [hS]; exact Finset.tsum_subtype S f
  have inv : ∀ (g : (Fin n → ℤ) → (Fin n → ℤ)), (∀ x, g (g x) = x) → (∀ x ∈ S, g x ∈ S) →
      ∀ f : (Fin n → ℤ) → ℤ, ∑ x ∈ S, f (g x) = ∑ x ∈ S, f x := by
    intro g hg hgS f
    exact Finset.sum_nbij' (f := fun x => f (g x)) (g := f) g g hgS hgS (fun x _ => hg x) (fun x _ => hg x) (fun _ _ => rfl)
  have flipinv : ∀ i (x : Fin n → ℤ), p2mFlip i (p2mFlip i x) = x := by
    intro i x; funext l; simp only [p2mFlip]; split_ifs <;> simp
  have swpinv : ∀ i j (x : Fin n → ℤ), p2mSwp i j (p2mSwp i j x) = x := by
    intro i j x; funext l; simp [p2mSwp]
  refine ⟨by rw [hS]; exact hne, by rw [hS]; exact S.finite_toSet, ?_, ?_⟩
  · intro i
    rw [hsum (fun x => x i)]
    have := inv (p2mFlip i) (flipinv i) (hflip i) (fun x => x i)
    simp only [p2mFlip, if_true, Finset.sum_neg_distrib] at this
    linarith
  · intro i j
    rw [hsum (fun x => x i * x j)]
    split_ifs with hij
    · subst hij
      have heq : ∀ l, ∑ x ∈ S, x l * x l = ∑ x ∈ S, x i * x i := by
        intro l
        have := inv (p2mSwp i l) (swpinv i l) (hswp i l) (fun x => x i * x i)
        simpa [p2mSwp] using this
      have htot : ∑ l : Fin n, ∑ x ∈ S, x l * x l = ∑ x ∈ S, (r:ℤ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        rw [← hnorm x hx]
        apply Finset.sum_congr rfl
        intro l _; ring
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
      rw [hS, Set.ncard_coe_finset]
      linarith
    · have := inv (p2mFlip i) (flipinv i) (hflip i) (fun x => x i * x j)
      simp only [p2mFlip, if_true, Ne.symm hij, if_false, neg_mul, Finset.sum_neg_distrib] at this
      have : ∑ x ∈ S, x i * x j = 0 := by linarith
      rw [this]; simp

lemma p2m_count (n j : ℕ) (hj : j ≤ n) :
    ∑ l : Fin n, ((if l.val < j then (2:ℤ) else 0)) ^ 2 = 4 * j := by
  have : ∀ l : Fin n, ((if l.val < j then (2:ℤ) else 0)) ^ 2 = (fun i : ℕ => if i < j then (4:ℤ) else 0) l.val := by
    intro l; simp only; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl (fun l _ => this l), Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < j then (4:ℤ) else 0) n]
  rw [← Finset.sum_range_add_sum_Ico _ hj]
  rw [Finset.sum_congr rfl (g := fun _ => (4:ℤ)) (fun i hi => by simp [Finset.mem_range.mp hi])]
  rw [Finset.sum_congr (s₁ := Finset.Ico j n) rfl (g := fun _ => (0:ℤ)) (fun i hi => by simp [(Finset.mem_Ico.mp hi).1])]
  simp; ring

lemma p2m_r_shell_eq_zero {k : ℕ} (x : Fin (4*k+2) → ℤ) (hx : x ∈ shell (4*k+2) (4*k+1)) : x 0 = 0 := by
  rcases hx.1 with h | h
  · have hd := p2m_four_dvd x h
    rw [hx.2] at hd
    push_cast at hd
    omega
  · have := p2m_coset_bound (m := 4*k+1) x h
    have h2 := hx.2
    push_cast at this h2
    nlinarith [sq_nonneg (x 0)]

theorem solution (k : ℕ) (hk : 0 < k) :
    (∀ r : ℕ, 0 < r → r < 4*k+1 →
      ((shell (4*k+2) r).Nonempty ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ r = 4*j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k → IsDesign (4*k+2) (4*j)) ∧
    (shell (4*k+2) (4*k+1)).Nonempty ∧ ¬ IsDesign (4*k+2) (4*k+1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr hrk
    constructor
    · rintro ⟨x, hx⟩
      have he := p2m_even_of_small x hx hrk
      have hd := p2m_four_dvd x he
      rw [hx.2] at hd
      have hd' : 4 ∣ r := by exact_mod_cast hd
      obtain ⟨j, rfl⟩ := hd'
      exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, hj1, hjk, rfl⟩
      refine ⟨fun l => if l.val < j then 2 else 0, Or.inl ?_, ?_⟩
      · intro i; simp only; split_ifs <;> decide
      · rw [p2m_count (4*k+2) j (by omega)]; push_cast; ring
  · intro j hj1 hjk
    have hfin := p2m_shell_finite (4*k+2) (4*j)
    refine p2m_design_of hfin.toFinset (by simp) ?_ ?_ ?_ ?_
    · refine ⟨fun l => if l.val < j then 2 else 0, ?_⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨Or.inl ?_, ?_⟩
      · intro i; simp only; split_ifs <;> decide
      · rw [p2m_count (4*k+2) j (by omega)]; push_cast; ring
    · intro i x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      have he := p2m_even_of_small x hx (by omega)
      refine ⟨Or.inl ?_, ?_⟩
      · intro l; simp only [p2mFlip]; split_ifs
        · exact (he l).neg
        · exact he l
      · rw [← hx.2]; apply Finset.sum_congr rfl; intro l _; simp only [p2mFlip]; split_ifs <;> ring
    · intro i i' x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      have he := p2m_even_of_small x hx (by omega)
      refine ⟨Or.inl (fun l => he _), ?_⟩
      rw [← hx.2]
      exact Equiv.sum_comp (Equiv.swap i i') (fun l => x l ^ 2)
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      exact hx.2
  · refine ⟨fun l => if l.val = 0 then 0 else 1, Or.inr ?_, ?_⟩
    · intro i; simp only; split_ifs <;> decide
    · rw [Fin.sum_univ_succ]; simp
  · rintro ⟨hne, hfin, _, h2⟩
    have := h2 0 0
    simp only [if_true] at this
    have hz : (∑' x : shell (4*k+2) (4*k+1), x.val 0 * x.val 0) = 0 := by
      rw [tsum_congr (g := fun _ => (0:ℤ)) (fun x => by rw [p2m_r_shell_eq_zero x.val x.2]; ring)]
      simp
    rw [hz] at this
    have hpos := (Set.ncard_pos hfin).mpr hne
    have : ((shell (4*k+2) (4*k+1)).ncard : ℤ) * ((4*k+1 : ℕ) : ℤ) > 0 := by positivity
    omega
