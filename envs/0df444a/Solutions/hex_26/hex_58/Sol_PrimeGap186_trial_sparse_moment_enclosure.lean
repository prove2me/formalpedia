-- Prove2me | solution 1 for PrimeGap186.trial_sparse_moment_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:14:41.51749+00:00
-- url     : https://prove2.me/submissions/93cea409-ca6c-4889-bbec-5c5bf5ee8178

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_64.hex_ac.Thm_PrimeGap186_trial_moment_single_coordinate
import Theorems.hex_f9.hex_19.Thm_PrimeGap186_trial_distinguished_moment
open MeasureTheory Set PrimeGap186
private lemma msBounds {α : Type} (S : ℕ) (u v : α → ℕ) (f : α → ℝ)
    (s : Multiset α) (h : ∀ i ∈ s, (u i:ℝ) ≤ S*(S*f i) ∧ (S:ℝ)*(S*f i) ≤ v i) :
    ((s.map u).sum : ℝ) ≤ S*(S*(s.map f).sum) ∧
    (S:ℝ)*(S*(s.map f).sum) ≤ (s.map v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, mul_add]
    exact ⟨add_le_add a.1 b.1,add_le_add a.2 b.2⟩

private lemma powerProduct (t : ℝ) (s : Multiset ℕ) :
    (s.map (fun v => t ^ v)).prod = t ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih => simp [ih,pow_add]

private lemma roundTrace (S a b l u : ℕ) (hS : 0 < S) (x : ℝ)
    (ha : (a:ℝ) ≤ S*(S*x)) (hb : (S:ℝ)*(S*x) ≤ b)
    (hl : l ≤ a/S) (hu : (b+S-1)/S ≤ u) :
    (l:ℝ) ≤ S*x ∧ S*x ≤ u := by
  have hp : (0:ℝ) < S := by exact_mod_cast hS
  constructor
  · have h := (Nat.mul_le_mul_left S hl).trans (Nat.mul_div_le a S)
    apply le_of_mul_le_mul_left _ hp
    exact le_trans (by exact_mod_cast h) ha
  · have h : b ≤ S*u := by
      have := Nat.mul_le_mul_left S hu
      have h := Nat.mod_lt (b+S-1) hS
      have e := Nat.mod_add_div (b+S-1) S
      omega
    apply le_of_mul_le_mul_left _ hp
    exact hb.trans (by exact_mod_cast h)

set_option maxHeartbeats 3200000 in
theorem solution (N S : ℕ) (hS : 0 < S) (a t : Fin N → ℝ)
    (l u : Fin N → ℕ → ℕ) (L U : ℕ → ℕ → Multiset ℕ → ℕ)
    (useRow : ℕ → Multiset ℕ → Prop) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    let C := fun (b : Fin N → ℕ → ℕ) (m : ℕ → Multiset ℕ → ℕ) (r e : ℕ) (s : Multiset ℕ) =>
      ∑ j : Fin N with j.val ≤ r,
        (s.antidiagonal.map (fun p => b j (e+p.1.sum) * m (r-j.val) p.2)).sum
    (∀ j v, (l j v : ℝ) ≤ S*(a j * t j ^ v) ∧ (S:ℝ)*(a j * t j ^ v) ≤ u j v) →
    (∀ s, useRow 1 s → ∀ r : Fin N,
      L 1 r.val s ≤ l r s.sum ∧ u r s.sum ≤ U 1 r.val s) →
    (∀ d s, 0 < d → useRow (d+1) s → ∃ (e : ℕ) (b : Multiset ℕ) (w : ℕ),
      ((s = 0 ∧ e = 0 ∧ b = 0 ∧ w = 1) ∨ (s = e ::ₘ b ∧ w = d+1)) ∧
      (∀ p ∈ b.antidiagonal, useRow d p.2) ∧
      ∀ r < N, L (d+1) r s ≤ (w*C l (L d) r e b)/S ∧
        (w*C u (U d) r e b+S-1)/S ≤ U (d+1) r s) →
    ∀ d s, 0 < d → useRow d s → ∀ r < N,
      (L d r s : ℝ) ≤ S*M d r s ∧ (S:ℝ)*M d r s ≤ U d r s := by
  intro M C hin hbase hstep d
  induction d with
  | zero => intro s h;omega
  | succ d ih =>
    intro s hd hs r hr
    by_cases h : d = 0
    · subst d
      let j : Fin N := ⟨r,hr⟩
      have E : M 1 r s = a j * t j ^ s.sum := trial_moment_single_coordinate N a t j s
      change (L 1 r s : ℝ) ≤ S * M 1 r s ∧ (S:ℝ) * M 1 r s ≤ U 1 r s
      rw [E]
      obtain ⟨lo,hi⟩ := hbase s hs j
      exact ⟨le_trans (by exact_mod_cast lo) (hin j s.sum).1,
        le_trans (hin j s.sum).2 (by exact_mod_cast hi)⟩
    have hp : 0 < d := Nat.pos_of_ne_zero h
    obtain ⟨e,b,w,hw,hb,hc⟩ := hstep d s hp hs
    let F := fun j : Fin N => (b.antidiagonal.map (fun p =>
      (a j * t j ^ (e+p.1.sum)) * M d (r-j.val) p.2)).sum
    have eq : M (d+1) r s = (w:ℝ) * ∑ j : Fin N with j.val ≤ r, F j := by
      rcases hw with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl⟩
      · change (∑ j : Fin N with j.val ≤ r, a j *
          ((0:Multiset ℕ).antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * M d (r-j.val) p.2)).sum) = _
        simp [F]
      · have ht : M (d+1) r (e ::ₘ b) = ((d+1 : ℕ) : ℝ) *
            ∑ j : Fin N with j.val ≤ r, a j * t j ^ e *
              (b.antidiagonal.map (fun p =>
                (p.1.map (fun v => t j ^ v)).prod * M d (r-j.val) p.2)).sum :=
          trial_distinguished_moment N d r e a t b
        rw [ht]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        unfold F
        rw [← Multiset.sum_map_mul_left]
        congr 1
        apply Multiset.map_congr rfl
        intro p _
        rw [powerProduct,pow_add]
        ring
    let G := fun (z : Fin N → ℕ → ℕ) (m : ℕ → Multiset ℕ → ℕ) (j : Fin N) =>
      (b.antidiagonal.map (fun p => z j (e+p.1.sum) * m (r-j.val) p.2)).sum
    have point (j : Fin N) : (G l (L d) j:ℝ) ≤ S*(S*F j) ∧
        (S:ℝ)*(S*F j) ≤ G u (U d) j := by
      unfold G F
      apply msBounds
      intro p hmem
      have hy := ih p.2 hp (hb p hmem) (r-j.val) (by omega)
      have hx := hin j (e+p.1.sum)
      simp only [Nat.cast_mul]
      rw [show (S:ℝ)*(S*((a j*t j^(e+p.1.sum))*M d (r-j.val) p.2)) =
        (S*(a j*t j^(e+p.1.sum)))*(S*M d (r-j.val) p.2) by ring]
      exact ⟨mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hx.1),
        mul_le_mul hx.2 hy.2 ((Nat.cast_nonneg _).trans hy.1) (Nat.cast_nonneg _)⟩
    have bounds := hc r hr
    refine roundTrace S _ _ _ _ hS _ ?_ ?_ bounds.1 bounds.2
    · rw [eq,show (S:ℝ)*(S*(w*(∑ j : Fin N with j.val ≤ r, F j))) =
        (w:ℝ)*(S*(S*(∑ j : Fin N with j.val ≤ r, F j))) by ring,Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold C
      rw [Nat.cast_sum,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (point j).1
    · rw [eq,show (S:ℝ)*(S*(w*(∑ j : Fin N with j.val ≤ r, F j))) =
        (w:ℝ)*(S*(S*(∑ j : Fin N with j.val ≤ r, F j))) by ring,Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold C
      rw [Nat.cast_sum,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (point j).2
