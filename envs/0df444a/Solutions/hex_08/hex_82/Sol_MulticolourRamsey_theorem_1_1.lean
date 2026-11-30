-- Prove2me | solution 1 for MulticolourRamsey.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T15:01:04.914989+00:00
-- url     : https://prove2.me/submissions/0be0a804-fdec-40e9-8167-92ab9b33704a

import Mathlib
import Definitions.hex_5a.hex_cf.Def_AppliedComb_Ramsey_hypergraphRamseyNumber
open Filter Finset
open scoped BigOperators

section -- RamseyCombinedRecurrence


namespace MulticolourRamsey.Recurrence

open Finset AppliedComb.Ramsey

private abbrev Coloring (n r : ℕ) :=
  {S : Finset (Fin n) // S.card = 2} → Fin r

/-- The index of the colour on the edge from the pivot. The diagonal
value is only used to make the fibre map total. -/
private def fromPivot {n r : ℕ} (χ : Coloring n r) (fallback : Fin r)
    (b u : Fin n) : Fin r :=
  if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else fallback

private def HasClique {n r : ℕ} (χ : Coloring n r) (h : Fin r → ℕ)
    (W : Finset (Fin n)) : Prop :=
  ∃ i : Fin r, ∃ H ⊆ W, H.card = h i ∧
    ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ H → χ ⟨S, hS⟩ = i

private lemma pair_with_pivot {n : ℕ} {b : Fin n} {S : Finset (Fin n)}
    (hS : S.card = 2) (hb : b ∈ S) :
    ∃ u ∈ S, b ≠ u ∧ S = {b, u} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact ⟨v, by simp, huv, rfl⟩
  · exact ⟨u, by simp, Ne.symm huv, Finset.pair_comm _ _⟩

private lemma large_fibre {n r q : ℕ} (hr : 2 ≤ r) (hq : 0 < q)
    (W : Finset (Fin n)) {b : Fin n} (hb : b ∈ W) (hW : r * q ≤ W.card)
    (f : Fin n → Fin r) :
    ∃ i : Fin r, q ≤ ((W.erase b).filter (fun u => f u = i)).card := by
  classical
  by_contra! h
  have htotal : (W.erase b).card = ∑ i : Fin r, ((W.erase b).filter (fun u => f u = i)).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hs : (∑ i : Fin r, ((W.erase b).filter (fun u => f u = i)).card) ≤ r * (q - 1) := by
    calc
      _ ≤ ∑ _i : Fin r, (q - 1) := Finset.sum_le_sum (fun i _ => by have := h i; omega)
      _ = _ := by simp
  have he : (W.erase b).card = W.card - 1 := Finset.card_erase_of_mem hb
  have hmul : r * (q - 1) + r = r * q := by
    calc
      _ = r * ((q - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  omega

private lemma sum_decrement {r : ℕ} (h : Fin r → ℕ) (i : Fin r) (hi : 1 ≤ h i) :
    (∑ j, Function.update h i (h i - 1) j) + 1 = ∑ j, h j := by
  classical
  let h' := Function.update h i (h i - 1)
  have he : (∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, h' j) =
      ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, h j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ h
  have h1 := Finset.sum_erase_add Finset.univ h' (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add Finset.univ h (Finset.mem_univ i)
  rw [he] at h1
  have hh : h' i = h i - 1 := by simp [h']
  rw [hh] at h1
  change (∑ j, h' j) + 1 = _
  omega

private theorem clique_aux {n r : ℕ} (hr : 2 ≤ r) (χ : Coloring n r) (m : ℕ) :
    ∀ (h : Fin r → ℕ) (W : Finset (Fin n)), (∑ i, h i) = m →
      r ^ m ≤ W.card → HasClique χ h W := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro h W hm hW
    have hrpos : 0 < r := by omega
    have hWpos : 0 < W.card := (pow_pos hrpos m).trans_le hW
    by_cases hsmall : ∃ i, h i ≤ 1
    · obtain ⟨i, hi⟩ := hsmall
      obtain ⟨H, hsub, hcard⟩ := Finset.exists_subset_card_eq (show h i ≤ W.card by omega)
      refine ⟨i, H, hsub, hcard, fun S hS hSH => ?_⟩
      have := Finset.card_le_card hSH
      omega
    · push_neg at hsmall
      let i0 : Fin r := ⟨0, hrpos⟩
      have hmpos : 0 < m := by
        have hi : h i0 ≤ ∑ i, h i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) (Finset.mem_univ i0)
        have hs := hsmall i0
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hWpos
      have hprod : r * r ^ (m - 1) ≤ W.card := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
        exact hW
      let f := fromPivot χ i0 b
      obtain ⟨i, hi⟩ := large_fibre hr (pow_pos hrpos (m - 1)) W hb hprod f
      let U := (W.erase b).filter (fun u => f u = i)
      let h' := Function.update h i (h i - 1)
      have hsum : ∑ j, h' j = m - 1 := by
        have hx := sum_decrement h i (by have := hsmall i; omega)
        change (∑ j, h' j) + 1 = ∑ j, h j at hx
        omega
      obtain ⟨j, H, hHU, hcard, hcol⟩ := ih (m - 1) (by omega) h' U hsum hi
      have hsub : H ⊆ W.erase b := fun u hu => (Finset.mem_filter.mp (hHU hu)).1
      have hHW := hsub.trans (Finset.erase_subset b W)
      by_cases hji : j = i
      · subst j
        have hbH : b ∉ H := fun hx => (Finset.notMem_erase b W) (hsub hx)
        have hcard' : H.card = h i - 1 := by simpa [h'] using hcard
        refine ⟨i, insert b H, Finset.insert_subset hb hHW, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hbH, hcard']
          exact Nat.sub_add_cancel (by have := hsmall i; omega)
        · intro S hS hSH
          by_cases hbS : b ∈ S
          · obtain ⟨u, hu, hbu, rfl⟩ := pair_with_pivot hS hbS
            have huH : u ∈ H := Finset.mem_of_mem_insert_of_ne (hSH hu) hbu.symm
            have hf : f u = i := (Finset.mem_filter.mp (hHU huH)).2
            simpa [f, fromPivot, hbu] using hf
          · exact hcol S hS (fun u hu =>
              Finset.mem_of_mem_insert_of_ne (hSH hu) (fun he => hbS (he ▸ hu)))
      · exact ⟨j, H, hHW, by simpa [h', Function.update_of_ne hji] using hcard, hcol⟩

/-- The elementary multicolour Erdős–Szekeres estimate in the platform model.
It also handles a zero target size, in which case the empty clique suffices. -/
theorem ramseyNumber_le_pow (r : ℕ) (hr : 2 ≤ r) (h : Fin r → ℕ) :
    hypergraphRamseyNumber 2 r h ≤ r ^ (∑ i, h i) := by
  have hrpos : 0 < r := by omega
  apply Nat.sInf_le
  refine ⟨pow_pos hrpos _, ?_⟩
  intro n hn χ
  obtain ⟨i, H, _, hcard, hcol⟩ :=
    clique_aux hr χ (∑ i, h i) h (Finset.univ : Finset (Fin n)) rfl (by simpa using hn)
  exact ⟨i, H, hcard, hcol⟩

#print axioms ramseyNumber_le_pow

end MulticolourRamsey.Recurrence

namespace MulticolourRamsey.Recurrence

open Finset AppliedComb.Ramsey

private lemma factorial_step_of_pos (n : ℕ) (hn : 0 < n) :
    n.factorial = n * (n - 1).factorial := by
  calc
    n.factorial = ((n-1)+1).factorial := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ = n * (n-1).factorial := by rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]

private lemma product_factorial_decrement {r : ℕ} (h : Fin r → ℕ)
    (i : Fin r) (hi : 0 < h i) :
    (∏ j, (h j).factorial) = h i * ∏ j, (Function.update h i (h i - 1) j).factorial := by
  classical
  let h' := Function.update h i (h i - 1)
  have hp : (∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, (h' j).factorial) =
      ∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, (h j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [h', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 := Finset.prod_erase_mul Finset.univ (fun j => (h' j).factorial) (Finset.mem_univ i)
  have h2 := Finset.prod_erase_mul Finset.univ (fun j => (h j).factorial) (Finset.mem_univ i)
  have hh : h' i = h i - 1 := by simp [h']
  rw [hp, hh] at h1
  change (∏ j, (h j).factorial) = h i * ∏ j, (h' j).factorial
  rw [← h1, ← h2, factorial_step_of_pos _ hi]
  ring

private lemma multinomial_decrement_sum {r : ℕ} (hr : 0 < r) (h : Fin r → ℕ)
    (hpos : ∀ i, 0 < h i) :
    (∑ i, Nat.multinomial Finset.univ (Function.update h i (h i - 1))) =
      Nat.multinomial Finset.univ h := by
  classical
  let m := ∑ i, h i
  let P := ∏ j, (h j).factorial
  have hP : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos (h i))
  have hm : 0 < m := by
    let i : Fin r := ⟨0,hr⟩
    exact (hpos i).trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) (Finset.mem_univ i))
  apply Nat.mul_left_cancel hP
  rw [Finset.mul_sum]
  calc
    (∑ i : Fin r, P * Nat.multinomial Finset.univ (Function.update h i (h i - 1))) =
        ∑ i : Fin r, h i * (m - 1).factorial := by
      apply Finset.sum_congr rfl
      intro i _
      have hd0 := sum_decrement h i (hpos i)
      have hd : (∑ j, Function.update h i (h i - 1) j) = m - 1 := by
        change (∑ j, Function.update h i (h i - 1) j) + 1 = m at hd0
        omega
      change (∏ j, (h j).factorial) * Nat.multinomial Finset.univ (Function.update h i (h i - 1)) = _
      rw [product_factorial_decrement h i (hpos i), Nat.mul_assoc, Nat.multinomial_spec, hd]
    _ = m * (m-1).factorial := (Finset.sum_mul ..).symm
    _ = m.factorial := (factorial_step_of_pos _ hm).symm
    _ = P * Nat.multinomial Finset.univ h := (Nat.multinomial_spec _ _).symm

private lemma large_fibre_of_sum {n r : ℕ} (hr : 2 ≤ r)
    (W : Finset (Fin n)) {b : Fin n} (hb : b ∈ W)
    (f : Fin n → Fin r) (q : Fin r → ℕ) (hW : (∑ i, q i) ≤ W.card) :
    ∃ i : Fin r, q i ≤ ((W.erase b).filter (fun u => f u = i)).card := by
  classical
  by_contra! h
  have htotal : (W.erase b).card = ∑ i : Fin r, ((W.erase b).filter (fun u => f u = i)).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have he : (W.erase b).card = W.card - 1 := Finset.card_erase_of_mem hb
  -- Use the stronger integral gap contributed by each colour class.
  have hs' : (∑ i : Fin r, (((W.erase b).filter (fun u => f u = i)).card + 1)) ≤ ∑ i, q i :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [Finset.sum_add_distrib] at hs'
  simp at hs'
  have hwpos := Finset.card_pos.2 ⟨b,hb⟩
  omega

private theorem clique_multinomial_aux {n r : ℕ} (hr : 2 ≤ r) (χ : Coloring n r) (m : ℕ) :
    ∀ (h : Fin r → ℕ) (W : Finset (Fin n)), (∑ i, h i) = m →
      Nat.multinomial Finset.univ h ≤ W.card → HasClique χ h W := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro h W hm hW
    have hrpos : 0 < r := by omega
    have hWpos : 0 < W.card := (Nat.multinomial_pos Finset.univ h).trans_le hW
    by_cases hsmall : ∃ i, h i ≤ 1
    · obtain ⟨i, hi⟩ := hsmall
      obtain ⟨H, hsub, hcard⟩ := Finset.exists_subset_card_eq (show h i ≤ W.card by omega)
      refine ⟨i, H, hsub, hcard, fun S hS hSH => ?_⟩
      have := Finset.card_le_card hSH
      omega
    · push Not at hsmall
      let i0 : Fin r := ⟨0, hrpos⟩
      have hpos : ∀ i, 0 < h i := fun i => (by have := hsmall i; omega)
      have hmpos : 0 < m := by
        have hi : h i0 ≤ ∑ i, h i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) (Finset.mem_univ i0)
        have hh := hpos i0
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hWpos
      let q := fun i : Fin r => Nat.multinomial Finset.univ (Function.update h i (h i - 1))
      let f := fromPivot χ i0 b
      have hsumq : (∑ i, q i) = Nat.multinomial Finset.univ h := multinomial_decrement_sum hrpos h hpos
      obtain ⟨i, hi⟩ := large_fibre_of_sum hr W hb f q (by simpa [hsumq] using hW)
      let U := (W.erase b).filter (fun u => f u = i)
      let h' := Function.update h i (h i - 1)
      have hsum : (∑ j, h' j) = m - 1 := by
        have hx := sum_decrement h i (hpos i)
        change (∑ j, h' j) + 1 = ∑ j, h j at hx
        omega
      obtain ⟨j, H, hHU, hcard, hcol⟩ := ih (m - 1) (by omega) h' U hsum hi
      have hsub : H ⊆ W.erase b := fun u hu => (Finset.mem_filter.mp (hHU hu)).1
      have hHW := hsub.trans (Finset.erase_subset b W)
      by_cases hji : j = i
      · subst j
        have hbH : b ∉ H := fun hx => (Finset.notMem_erase b W) (hsub hx)
        have hcard' : H.card = h i - 1 := by simpa [h'] using hcard
        refine ⟨i, insert b H, Finset.insert_subset hb hHW, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hbH, hcard']
          exact Nat.sub_add_cancel (hpos i)
        · intro S hS hSH
          by_cases hbS : b ∈ S
          · obtain ⟨u, hu, hbu, rfl⟩ := pair_with_pivot hS hbS
            have huH : u ∈ H := Finset.mem_of_mem_insert_of_ne (hSH hu) hbu.symm
            have hf : f u = i := (Finset.mem_filter.mp (hHU huH)).2
            simpa [f, fromPivot, hbu] using hf
          · exact hcol S hS (fun u hu =>
              Finset.mem_of_mem_insert_of_ne (hSH hu) (fun he => hbS (he ▸ hu)))
      · exact ⟨j, H, hHW, by simpa [h', Function.update_of_ne hji] using hcard, hcol⟩

/-- The multinomial Erdős–Szekeres bound used in the last case of Theorem 5.1. -/
theorem ramseyNumber_le_multinomial (r : ℕ) (hr : 2 ≤ r) (h : Fin r → ℕ) :
    hypergraphRamseyNumber 2 r h ≤ Nat.multinomial Finset.univ h := by
  apply Nat.sInf_le
  refine ⟨Nat.multinomial_pos Finset.univ h, ?_⟩
  intro n hn χ
  obtain ⟨i,H,_,hcard,hcol⟩ :=
    clique_multinomial_aux hr χ (∑ i, h i) h Finset.univ rfl (by simpa using hn)
  exact ⟨i,H,hcard,hcol⟩

#print axioms ramseyNumber_le_multinomial

end MulticolourRamsey.Recurrence

namespace MulticolourRamsey.Recurrence

open Finset

private lemma coefficient_step_nat {r : ℕ} (h : Fin r → ℕ) (j : Fin r) (hj : 0 < h j) :
    (∑ i, h i) * Nat.multinomial Finset.univ (Function.update h j (h j - 1)) =
      h j * Nat.multinomial Finset.univ h := by
  let m := ∑ i, h i
  let P := ∏ i, (h i).factorial
  let h' := Function.update h j (h j - 1)
  have hP : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos (h i))
  have hm : 0 < m := hj.trans_le
    (Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) (Finset.mem_univ j))
  have hd : ∑ i, h' i = m - 1 := by
    have hd0 := sum_decrement h j hj
    change (∑ i, h' i) + 1 = m at hd0
    omega
  have hnext : P * Nat.multinomial Finset.univ h' = h j * (m - 1).factorial := by
    change (∏ i, (h i).factorial) * Nat.multinomial Finset.univ h' = _
    rw [product_factorial_decrement h j hj, Nat.mul_assoc, Nat.multinomial_spec, hd]
  have hcur : P * Nat.multinomial Finset.univ h = m.factorial :=
    Nat.multinomial_spec _ _
  apply Nat.mul_left_cancel hP
  change P * (m * Nat.multinomial Finset.univ h') = P * (h j * Nat.multinomial Finset.univ h)
  rw [mul_left_comm P m, hnext, mul_left_comm m (h j), ← factorial_step_of_pos m hm,
      ← hcur, mul_left_comm (h j) P]

def shortenedTargets {r : ℕ} (k t : ℕ) (j : Fin r) : Fin r → ℕ :=
  Function.update (fun _ => k) j (k - t)

theorem sum_shortenedTargets {r : ℕ} (k t : ℕ) (j : Fin r) (htk : t ≤ k) :
    (∑ i, shortenedTargets k t j i) = r * k - t := by
  have heq : shortenedTargets k t j = fun i => k - (if i = j then t else 0) := by
    funext i
    by_cases hij : i = j
    · subst i
      simp [shortenedTargets]
    · simp [shortenedTargets, hij, Function.update_of_ne hij]
  rw [heq, Finset.sum_tsub_distrib Finset.univ (fun i _ => by split <;> omega)]
  simp

private lemma shortenedTargets_step {r : ℕ} (k t : ℕ) (j : Fin r) :
    Function.update (shortenedTargets k t j) j (shortenedTargets k t j j - 1) =
      shortenedTargets k (t + 1) j := by
  funext i
  by_cases hij : i = j
  · subst i
    simp [shortenedTargets]
    omega
  · simp [shortenedTargets, Function.update_of_ne hij]

private lemma coefficient_step_real {r : ℕ} (hr : 0 < r) (k t : ℕ) (htk : t < k) (j : Fin r) :
    (Nat.multinomial Finset.univ (shortenedTargets k (t+1) j) : ℝ) =
      (Nat.multinomial Finset.univ (shortenedTargets k t j) : ℝ) *
        (((k : ℝ) - t) / ((r : ℝ) * k - t)) := by
  have hpos : 0 < shortenedTargets k t j j := by
    simp [shortenedTargets]
    omega
  have hN := coefficient_step_nat (shortenedTargets k t j) j hpos
  rw [sum_shortenedTargets k t j htk.le, shortenedTargets_step] at hN
  have hJ : shortenedTargets k t j j = k - t := by simp [shortenedTargets]
  rw [hJ] at hN
  have htrk : t < r * k := htk.trans_le (Nat.le_mul_of_pos_left k hr)
  have hD : 0 < ((r : ℝ) * k - t) := by
    apply sub_pos.mpr
    exact_mod_cast htrk
  have hR := congrArg (fun x : ℕ => (x : ℝ)) hN
  push_cast [Nat.cast_sub htrk.le, Nat.cast_sub htk.le] at hR
  rw [← mul_div_assoc, eq_div_iff hD.ne']
  simpa [mul_comm] using hR

/-- Exact factorial ratio for shortening a single colour class. -/
theorem shortened_multinomial_eq_product {r : ℕ} (hr : 0 < r) (k t : ℕ) (htk : t ≤ k) (j : Fin r) :
    (Nat.multinomial Finset.univ (shortenedTargets k t j) : ℝ) =
      (Nat.multinomial (Finset.univ : Finset (Fin r)) (fun _ => k) : ℝ) *
        ∏ i ∈ Finset.range t, (((k : ℝ) - i) / ((r : ℝ) * k - i)) := by
  induction t with
  | zero =>
    have h0 : shortenedTargets k 0 j = fun _ => k := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [shortenedTargets]
      · simp [shortenedTargets, Function.update_of_ne hij]
    simp [h0]
  | succ t ih =>
    rw [coefficient_step_real hr k t (by omega) j, ih (by omega), Finset.prod_range_succ, mul_assoc]

theorem multinomial_le_colour_power {r : ℕ} (h : Fin r → ℕ) :
    Nat.multinomial Finset.univ h ≤ r ^ (∑ i, h i) := by
  classical
  let m := ∑ i, h i
  have hm : h ∈ Finset.piAntidiag Finset.univ m :=
    Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ => Finset.mem_univ _⟩
  have hexp := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin r)) (fun _ => (1 : ℕ)) m
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_id, one_pow, Finset.prod_const_one] at hexp
  rw [hexp]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (Nat.multinomial Finset.univ i)) hm

#print axioms shortened_multinomial_eq_product
#print axioms multinomial_le_colour_power

end MulticolourRamsey.Recurrence


namespace MulticolourRamsey.Recurrence

open Finset AppliedComb.Ramsey

/-- The recurrence supplies a positive witness for the infimum in the
platform definition, also when some colour targets are below two. -/
theorem ramseyNumber_is_bound (r : ℕ) (hr : 2 ≤ r) (h : Fin r → ℕ) :
    IsHypergraphRamseyBound 2 r h (hypergraphRamseyNumber 2 r h) := by
  have nonempty : {N : ℕ | 0 < N ∧ IsHypergraphRamseyBound 2 r h N}.Nonempty := by
    refine ⟨r ^ (∑ i, h i), pow_pos (by omega) _, ?_⟩
    intro n hn χ
    obtain ⟨i, H, _, hcard, hcol⟩ :=
      clique_aux hr χ (∑ i, h i) h (Finset.univ : Finset (Fin n)) rfl (by simpa using hn)
    exact ⟨i, H, hcard, hcol⟩
  exact (Nat.sInf_mem nonempty).2

end MulticolourRamsey.Recurrence

end

section -- RamseyAnalytic


set_option autoImplicit false

namespace MulticolourRamsey

theorem ramsey_exponential_bound
    (r k n : ℕ) (hr : 2 ≤ r) (hn : n ≤ r * k)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsum : ε ^ 2 * (k : ℝ) ≤ (n : ℝ)) :
    (r : ℝ) ^ (r * k - n) ≤
      Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) * ((1 + ε) / (r : ℝ)) ^ n *
        (r : ℝ) ^ (r * k) := by
  have hbase : 0 < 1 + ε := by positivity
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog : ε / 2 ≤ Real.log (1 + ε) := calc
    ε / 2 ≤ ε / (1 + ε) :=
      div_le_div_of_nonneg_left hε0.le hbase (by linarith)
    _ = 1 - (1 + ε)⁻¹ := by field_simp; ring
    _ ≤ Real.log (1 + ε) := Real.one_sub_inv_le_log_of_pos hbase
  have hexponent : ε ^ 3 * (k : ℝ) / 2 ≤ (n : ℝ) * Real.log (1 + ε) := calc
    ε ^ 3 * (k : ℝ) / 2 = (ε ^ 2 * (k : ℝ)) * (ε / 2) := by ring
    _ ≤ (n : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ (n : ℝ) * Real.log (1 + ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hfactor : 1 ≤ Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) * (1 + ε) ^ n := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (-(ε ^ 3 * (k : ℝ) / 2) + (n : ℝ) * Real.log (1 + ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hbase]
  have hpower : (r : ℝ) ^ (r * k) = (r : ℝ) ^ n * (r : ℝ) ^ (r * k - n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  calc
    (r : ℝ) ^ (r * k - n) ≤
        (Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) * (1 + ε) ^ n) *
          (r : ℝ) ^ (r * k - n) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor
        (pow_nonneg hrPos.le (r * k - n))
    _ = Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) *
        (((1 + ε) ^ n / (r : ℝ) ^ n) * (r : ℝ) ^ n) * (r : ℝ) ^ (r * k - n) := by
      rw [div_mul_cancel₀ _ (by positivity)]
    _ = _ := by
      rw [div_pow, hpower]
      ac_rfl

end MulticolourRamsey

#print axioms MulticolourRamsey.ramsey_exponential_bound

end

section -- RamseyCombinedBound


namespace MulticolourRamsey

open AppliedComb.Ramsey

/-- The off-diagonal estimate of Balister et al., arXiv:2410.17197v2, Lemma 5.3. -/
theorem offDiagonalBound (k r : ℕ) (_hk : 2 ≤ k) (hr : 2 ≤ r) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (s : Fin r → ℕ) (hs : ∀ i, s i ≤ k)
    (hsum : ε ^ 2 * (k : ℝ) ≤ ∑ i, (s i : ℝ)) :
    (hypergraphRamseyNumber 2 r (fun i => k - s i) : ℝ) ≤
      Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) * ((1 + ε) / (r : ℝ)) ^ (∑ i, s i) * (r : ℝ) ^ (r * k) := by
  have hle : ∑ i, s i ≤ r * k := by
    calc
      _ ≤ ∑ _i : Fin r, k := Finset.sum_le_sum (fun i _ => hs i)
      _ = _ := by simp
  have hexp : (∑ i : Fin r, (k - s i)) = r * k - ∑ i, s i := by
    simpa using Finset.sum_tsub_distrib (Finset.univ : Finset (Fin r)) (fun i _ => hs i)
  have hRam := Recurrence.ramseyNumber_le_pow r hr (fun i => k - s i)
  rw [hexp] at hRam
  have hcast : (hypergraphRamseyNumber 2 r (fun i => k - s i) : ℝ) ≤
      (r : ℝ) ^ (r * k - ∑ i, s i) := by exact_mod_cast hRam
  exact hcast.trans (ramsey_exponential_bound r k (∑ i, s i) hr hle ε hε0 hε1
    (by simpa only [Nat.cast_sum] using hsum))

end MulticolourRamsey

end

section -- RamseyBookFinishCombined


open Finset AppliedComb.Ramsey
open scoped BigOperators

namespace MulticolourRamsey

abbrev FinishColoring (n r : ℕ) :=
  {S : Finset (Fin n) // S.card = 2} → Fin r

/-- Restrict a colouring to the ordered copy of the reservoir, apply the
platform's Ramsey property there, and map the clique back. -/
theorem clique_in_reservoir {n r : ℕ} (χ : FinishColoring n r)
    (W : Finset (Fin n)) (h : Fin r → ℕ) (N : ℕ)
    (hram : IsHypergraphRamseyBound 2 r h N) (hW : N ≤ W.card) :
    ∃ i : Fin r, ∃ H ⊆ W, H.card = h i ∧
      ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ H → χ ⟨S, hS⟩ = i := by
  classical
  let e : Fin W.card ↪ Fin n := (W.orderEmbOfFin rfl).toEmbedding
  let restrict : FinishColoring W.card r :=
    fun S => χ ⟨S.val.map e, by rw [Finset.card_map, S.property]⟩
  obtain ⟨i, H, hH, hcolor⟩ := hram W.card hW restrict
  refine ⟨i, H.map e, ?_, by simpa using hH, ?_⟩
  · intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact W.orderEmbOfFin_mem rfl j
  · intro S hS hSH
    let T := S.preimage e e.injective.injOn
    have hmap : T.map e = S := by
      ext v
      constructor
      · intro hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_preimage.mp hj
      · intro hv
        obtain ⟨j, hj⟩ := Finset.coe_map_subset_range e H (hSH hv)
        exact Finset.mem_map.mpr ⟨j, Finset.mem_preimage.mpr (hj ▸ hv), hj⟩
    have hTS : T.card = 2 := by rw [← Finset.card_map e, hmap, hS]
    have hTH : T ⊆ H := Finset.map_subset_map.mp (hmap ▸ hSH)
    have hc := hcolor T hTS hTH
    change χ ⟨T.map e, _⟩ = i at hc
    have he : (⟨T.map e, by rw [Finset.card_map, hTS]⟩ :
        {S : Finset (Fin n) // S.card = 2}) = ⟨S, hS⟩ := Subtype.ext hmap
    exact he ▸ hc

/-- Across a common reservoir, a family of colour-specific books yields a
diagonal clique as soon as the reservoir meets the off-diagonal threshold. -/
theorem clique_of_books {n r k : ℕ} (hr : 2 ≤ r) (χ : FinishColoring n r)
    (A : Fin r → Finset (Fin n)) (W : Finset (Fin n))
    (hdisj : ∀ i, Disjoint (A i) W)
    (hbook : ∀ (i : Fin r) (S : Finset (Fin n)) (hS : S.card = 2),
      S ⊆ A i ∪ W → ¬ S ⊆ W → χ ⟨S, hS⟩ = i)
    (hW : hypergraphRamseyNumber 2 r (fun i => k - (A i).card) ≤ W.card) :
    ∃ i : Fin r, ∃ H : Finset (Fin n), H.card = k ∧
      ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ H → χ ⟨S, hS⟩ = i := by
  classical
  by_cases large : ∃ i, k ≤ (A i).card
  · obtain ⟨i, hA⟩ := large
    obtain ⟨H, hHA, hH⟩ := Finset.exists_subset_card_eq hA
    refine ⟨i, H, hH, fun S hS hSH => hbook i S hS
      (hSH.trans (hHA.trans Finset.subset_union_left)) ?_⟩
    intro hSW
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (hS ▸ (by decide : 0 < (2 : ℕ)))
    exact Finset.disjoint_left.mp (hdisj i) (hHA (hSH hv)) (hSW hv)
  · have hA : ∀ i, (A i).card ≤ k := by
      intro i
      exact le_of_lt (lt_of_not_ge (fun hi => large ⟨i, hi⟩))
    obtain ⟨i, H, hHW, hH, hcolor⟩ := clique_in_reservoir χ W
      (fun i => k - (A i).card) _ (Recurrence.ramseyNumber_is_bound r hr _) hW
    have hd : Disjoint (A i) H := (hdisj i).mono_right hHW
    refine ⟨i, A i ∪ H, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, hH]
      exact Nat.add_sub_of_le (hA i)
    · intro S hS hSH
      by_cases hSW : S ⊆ W
      · apply hcolor S hS
        intro v hv
        rcases Finset.mem_union.mp (hSH hv) with hvA | hvH
        · exact (Finset.disjoint_left.mp (hdisj i) hvA (hSW hv)).elim
        · exact hvH
      · apply hbook i S hS _ hSW
        exact hSH.trans (Finset.union_subset_union_right hHW)

theorem clique_from_large_total_spine {n r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (ε d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hd : d ≤ ε ^ 3 / 2)
    (χ : FinishColoring n r) (A : Fin r → Finset (Fin n)) (W : Finset (Fin n))
    (hdisj : ∀ i, Disjoint (A i) W)
    (hbook : ∀ (i : Fin r) (S : Finset (Fin n)) (hS : S.card = 2),
      S ⊆ A i ∪ W → ¬ S ⊆ W → χ ⟨S, hS⟩ = i)
    (hn : Real.exp (-(d * (k : ℝ))) * (r : ℝ) ^ (r * k) ≤ (n : ℝ))
    (hsize : ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card) * (n : ℝ) ≤ (W.card : ℝ))
    (hsum : ε ^ 2 * (k : ℝ) ≤ ∑ i, ((A i).card : ℝ)) :
    ∃ i : Fin r, ∃ H : Finset (Fin n), H.card = k ∧
      ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ H → χ ⟨S, hS⟩ = i := by
  classical
  by_cases large : ∃ i, k ≤ (A i).card
  · obtain ⟨i, hA⟩ := large
    obtain ⟨H, hHA, hH⟩ := Finset.exists_subset_card_eq hA
    refine ⟨i, H, hH, fun S hS hSH => hbook i S hS
      (hSH.trans (hHA.trans Finset.subset_union_left)) ?_⟩
    intro hSW
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (hS ▸ (by decide : 0 < (2 : ℕ)))
    exact Finset.disjoint_left.mp (hdisj i) (hHA (hSH hv)) (hSW hv)
  · have hA : ∀ i, (A i).card ≤ k := by
      intro i
      exact le_of_lt (lt_of_not_ge (fun hi => large ⟨i, hi⟩))
    apply clique_of_books hr χ A W hdisj hbook
    suffices h : (hypergraphRamseyNumber 2 r (fun i => k - (A i).card) : ℝ) ≤ (W.card : ℝ) by
      exact_mod_cast h
    have hRam := offDiagonalBound k r hk hr ε hε0 hε1 (fun i => (A i).card) hA hsum
    refine hRam.trans ?_
    let q := ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hrpow : 0 ≤ (r : ℝ) ^ (r * k) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    have he : Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) ≤ Real.exp (-(d * (k : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) * q * (r : ℝ) ^ (r*k)
          = q * (Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) * (r : ℝ) ^ (r*k)) := by ring
      _ ≤ q * (Real.exp (-(d * (k : ℝ))) * (r : ℝ) ^ (r*k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hrpow) hq
      _ ≤ q * (n : ℝ) := mul_le_mul_of_nonneg_left hn hq
      _ ≤ (W.card : ℝ) := hsize

end MulticolourRamsey

#print axioms MulticolourRamsey.clique_in_reservoir
#print axioms MulticolourRamsey.clique_of_books
#print axioms MulticolourRamsey.clique_from_large_total_spine

end

section -- RamseyFallingProduct


namespace MulticolourRamsey.Appendix

open Finset

private lemma sum_range_real (t : ℕ) :
    (∑ i ∈ Finset.range t, (i : ℝ)) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma falling_ratio_le (r k i : ℕ) (hr : 2 ≤ r) (hi : i < k) :
    ((k : ℝ) - i) / ((r : ℝ) * k - i) ≤
      (1 / (r : ℝ)) * Real.exp ((-((r : ℝ) - 1) / ((r : ℝ) * k)) * i) := by
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : 0 < (r : ℝ) := by linarith
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast hi
  have him : (i : ℝ) < (r : ℝ) * k :=
    hik.trans_le (le_mul_of_one_le_left hk0 hr1)
  have hd : 0 < (r : ℝ) * k - i := sub_pos.mpr him
  have hratio : ((k : ℝ) - i) / ((r : ℝ) * k - i) =
      (1 / (r : ℝ)) * (1 - (((r : ℝ) - 1) * i) / ((r : ℝ) * k - i)) := by
    let z : ℝ := (r : ℝ) * k - i
    have hz : z ≠ 0 := hd.ne'
    change ((k : ℝ) - i) / z = (1 / (r : ℝ)) * (1 - (((r : ℝ) - 1) * i) / z)
    have hn : (r : ℝ) * ((k : ℝ) - i) = z - (((r : ℝ) - 1) * i) := by
      dsimp [z]
      ring
    calc
      _ = (1 / (r : ℝ)) * (((r : ℝ) * ((k : ℝ) - i)) / z) := by
        rw [← mul_div_assoc, one_div, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
      _ = _ := by rw [hn, sub_div, div_self hz]
  rw [hratio]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hnum : 0 ≤ (((r : ℝ) - 1) * i) := mul_nonneg (by linarith) (by positivity)
  have hle : (((r : ℝ) - 1) * i) / ((r : ℝ) * k) ≤
      (((r : ℝ) - 1) * i) / ((r : ℝ) * k - i) :=
    div_le_div_of_nonneg_left hnum hd (sub_le_self _ (by positivity))
  have hexpand : -((r : ℝ) - 1) / ((r : ℝ) * k) * i =
      -((((r : ℝ) - 1) * i) / ((r : ℝ) * k)) := by ring
  have hlinear := Real.add_one_le_exp (((-((r : ℝ) - 1) / ((r : ℝ) * k)) * i))
  rw [hexpand] at hlinear ⊢
  exact (by linarith : 1 - (((r : ℝ) - 1) * i) / ((r : ℝ) * k - i) ≤
    -((((r : ℝ) - 1) * i) / ((r : ℝ) * k)) + 1).trans hlinear

/-- The falling-product estimate used in the proof of Lemma A.1. -/
theorem fallingProductBound (r k t : ℕ) (hr : 2 ≤ r) (ht : 3 ≤ t) (htk : t ≤ k) :
    (r : ℝ) ^ (r*k) *
        (∏ i ∈ range t, ((k : ℝ) - i) / ((r : ℝ) * k - i)) ≤
      Real.exp (-(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k))) *
        (r : ℝ) ^ (r*k - t) := by
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : 0 < (r : ℝ) := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let a := -((r : ℝ) - 1) / ((r : ℝ) * k)
  have hprod : (∏ i ∈ range t, ((k : ℝ) - i) / ((r : ℝ) * k - i)) ≤
      ∏ i ∈ range t, (1 / (r : ℝ)) * Real.exp (a * i) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hil : i < k := (Finset.mem_range.1 hi).trans_le htk
      have hri : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hil.le
      apply div_nonneg (sub_nonneg.mpr hri)
      have hrk := le_mul_of_one_le_left hk0.le hr1
      exact sub_nonneg.mpr (hri.trans hrk)
    · intro i hi
      exact falling_ratio_le r k i hr ((Finset.mem_range.1 hi).trans_le htk)
  have hsumexp :
      (∏ i ∈ range t, (1 / (r : ℝ)) * Real.exp (a * i)) =
      (1 / (r : ℝ)) ^ t * Real.exp (a * ((t : ℝ) * ((t : ℝ) - 1) / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum,
      ← Finset.mul_sum, sum_range_real]
  have ht3 : 3 ≤ (t : ℝ) := by exact_mod_cast ht
  have hb : ((t : ℝ)^2 / 3) ≤ (t : ℝ) * ((t : ℝ) - 1) / 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (t : ℝ) - 3 by linarith) (show 0 ≤ (t : ℝ) by positivity)]
  have ha : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hexp :
      a * ((t : ℝ) * ((t : ℝ) - 1) / 2) ≤
      -(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k)) := by
    calc
      _ ≤ a * ((t : ℝ)^2 / 3) := mul_le_mul_of_nonpos_left hb ha
      _ = _ := by
        dsimp [a]
        field_simp
  have htn : t ≤ r*k := htk.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsplit : (r : ℝ) ^ (r*k - t) * (r : ℝ) ^ t = (r : ℝ) ^ (r*k) := by
    rw [← pow_add, Nat.sub_add_cancel htn]
  have hcancel : (r : ℝ) ^ (r*k) * (1 / (r : ℝ)) ^ t = (r : ℝ) ^ (r*k - t) := by
    rw [div_pow, one_pow, mul_one_div, ← hsplit, mul_div_cancel_right₀ _ (pow_ne_zero _ hr0.ne')]
  calc
    _ ≤ (r : ℝ) ^ (r*k) * ((1 / (r : ℝ)) ^ t *
        Real.exp (a * ((t : ℝ) * ((t : ℝ) - 1) / 2))) :=
      mul_le_mul_of_nonneg_left (hprod.trans_eq hsumexp) (by positivity)
    _ = Real.exp (a * ((t : ℝ) * ((t : ℝ) - 1) / 2)) * (r : ℝ) ^ (r*k-t) := by
      rw [← mul_assoc, hcancel, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)

#print axioms fallingProductBound

end MulticolourRamsey.Appendix

end

section -- RamseyCombinedAppendixA


namespace MulticolourRamsey.Appendix

open Finset MulticolourRamsey.Recurrence AppliedComb.Ramsey

/-- The single-shortened multinomial estimate in Balister et al., Lemma A.1. -/
theorem shortened_multinomial_le (r k t : ℕ) (hr : 2 ≤ r)
    (ht : 3 ≤ t) (htk : t ≤ k) (j : Fin r) :
    (Nat.multinomial Finset.univ (shortenedTargets k t j) : ℝ) ≤
      Real.exp (-(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k))) *
        (r : ℝ) ^ (r*k - t) := by
  have hrpos : 0 < r := by omega
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  rw [shortened_multinomial_eq_product hrpos k t htk j]
  have hNat : Nat.multinomial (Finset.univ : Finset (Fin r)) (fun _ => k) ≤ r ^ (r*k) := by
    simpa using multinomial_le_colour_power (fun _ : Fin r => k)
  have hReal : (Nat.multinomial (Finset.univ : Finset (Fin r)) (fun _ => k) : ℝ) ≤
      (r : ℝ) ^ (r*k) := by exact_mod_cast hNat
  have hp : 0 ≤ ∏ i ∈ Finset.range t, (((k : ℝ) - i) / ((r : ℝ) * k - i)) := by
    apply Finset.prod_nonneg
    intro i hi
    have hi' : i ≤ k := (Finset.mem_range.mp hi).le.trans htk
    have hic : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi'
    apply div_nonneg (sub_nonneg.mpr hic)
    exact sub_nonneg.mpr (hic.trans (le_mul_of_one_le_left (by positivity) hr1))
  exact (mul_le_mul_of_nonneg_right hReal hp).trans (fallingProductBound r k t hr ht htk)

/-- The off-diagonal quantitative input to the page threshold in the book argument. -/
theorem shortened_ramsey_le (r k t : ℕ) (hr : 2 ≤ r)
    (ht : 3 ≤ t) (htk : t ≤ k) (j : Fin r) :
    (hypergraphRamseyNumber 2 r (shortenedTargets k t j) : ℝ) ≤
      Real.exp (-(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k))) *
        (r : ℝ) ^ (r*k - t) :=
  (Nat.cast_le.2 (ramseyNumber_le_multinomial r hr _)).trans (shortened_multinomial_le r k t hr ht htk j)

#print axioms shortened_multinomial_le
#print axioms shortened_ramsey_le

end MulticolourRamsey.Appendix

end

section -- RamseyBookPrepare


namespace MulticolourRamsey.BookPreparation

open Finset

abbrev Coloring (n r : ℕ) := {S : Finset (Fin n) // S.card = 2} → Fin r

def colourFrom {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (b u : Fin n) : Fin r :=
  if h : b ≠ u then χ ⟨{b,u}, Finset.card_pair h⟩ else ⟨0, hr⟩

def neighbours {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (U : Finset (Fin n)) (b : Fin n) (i : Fin r) : Finset (Fin n) :=
  (U.erase b).filter (fun u => colourFrom χ hr b u = i)

def nearRegular {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (ε : ℝ)
    (U : Finset (Fin n)) : Prop :=
  ∀ (i : Fin r) (b : Fin n), b ∈ U →
    (1 / (r : ℝ) - ε) * (U.card : ℝ) - 1 ≤ ((neighbours χ hr U b i).card : ℝ)

def monochromaticBook {n r : ℕ} (χ : Coloring n r) (i : Fin r)
    (A W : Finset (Fin n)) : Prop :=
  ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ A ∪ W → ¬ S ⊆ W → χ ⟨S,hS⟩ = i

private theorem large_other_colour {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε) (U : Finset (Fin n)) (b : Fin n) (hb : b ∈ U) (ℓ : Fin r)
    (hbad : ((neighbours χ hr U b ℓ).card : ℝ) < (1 / (r : ℝ) - ε) * (U.card : ℝ) - 1) :
    ∃ j : Fin r, j ≠ ℓ ∧ ((1 + ε) / (r : ℝ)) * (U.card : ℝ) ≤
      ((neighbours χ hr U b j).card : ℝ) := by
  classical
  let M : Fin r → ℝ := fun i => ((neighbours χ hr U b i).card : ℝ)
  have hcard : (U.erase b).card = ∑ i : Fin r, (neighbours χ hr U b i).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have herase : ((U.erase b).card : ℝ) = (U.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hb, Nat.cast_sub (Finset.card_pos.mpr ⟨b,hb⟩)]
    norm_num
  have hsum : (∑ i, M i) = (U.card : ℝ) - 1 := by
    calc
      _ = ((U.erase b).card : ℝ) := by simp only [M, ← Nat.cast_sum, ← hcard]
      _ = _ := herase
  have hp : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  by_contra! hn
  let colours := (Finset.univ : Finset (Fin r)).erase ℓ
  have hrem : (∑ i ∈ colours, M i) ≤ ((r : ℝ) - 1) * (((1 + ε) / (r : ℝ)) * (U.card : ℝ)) := by
    calc
      _ ≤ ∑ _i ∈ colours, (((1 + ε) / (r : ℝ)) * (U.card : ℝ)) :=
        Finset.sum_le_sum (fun i hi => le_of_lt (hn i (Finset.ne_of_mem_erase hi)))
      _ = _ := by
        simp [colours, Nat.cast_sub (by omega : 1 ≤ r)]
  have hsplit := Finset.sum_erase_add Finset.univ M (Finset.mem_univ ℓ)
  change (∑ i ∈ colours, M i) + M ℓ = (∑ i, M i) at hsplit
  change M ℓ < (1 / (r : ℝ) - ε) * (U.card : ℝ) - 1 at hbad
  have coeff : (1 / (r : ℝ) - ε) + ((r : ℝ) - 1) * ((1 + ε) / (r : ℝ)) =
      1 - ε / (r : ℝ) := by field_simp; ring
  have hprod := congrArg (fun x : ℝ => x * (U.card : ℝ)) coeff
  have hnonneg : 0 ≤ ε / (r : ℝ) * (U.card : ℝ) := by positivity
  linarith

private structure Collection {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (ε : ℝ)
    (U : Finset (Fin n)) where
  spine : Fin r → Finset (Fin n)
  reservoir : Finset (Fin n)
  spine_sub : ∀ i, spine i ⊆ U
  reservoir_sub : reservoir ⊆ U
  spine_disjoint : ∀ i j, i ≠ j → Disjoint (spine i) (spine j)
  reservoir_disjoint : ∀ i, Disjoint (spine i) reservoir
  mono : ∀ i, monochromaticBook χ i (spine i) reservoir
  regular : nearRegular χ hr ε reservoir
  weighted_card : ((1 + ε) / (r : ℝ)) ^ (∑ i, (spine i).card) * (U.card : ℝ) ≤
    (reservoir.card : ℝ)

private theorem grow_sum {n r : ℕ} (A : Fin r → Finset (Fin n)) (j : Fin r)
    (b : Fin n) (h : b ∉ A j) :
    (∑ i, (Function.update A j (insert b (A j)) i).card) = (∑ i, (A i).card) + 1 := by
  let A' := Function.update A j (insert b (A j))
  have he : (∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, (A' i).card) =
      (∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, (A i).card) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [A', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h1 := Finset.sum_erase_add Finset.univ (fun i => (A' i).card) (Finset.mem_univ j)
  have h2 := Finset.sum_erase_add Finset.univ (fun i => (A i).card) (Finset.mem_univ j)
  have hcard : (A' j).card = (A j).card + 1 := by
    simpa [A'] using Finset.card_insert_of_notMem h
  rw [he, hcard] at h1
  change (∑ i, (A' i).card) = _
  omega

private theorem pair_with_pivot {n : ℕ} {b : Fin n} {S : Finset (Fin n)}
    (hS : S.card = 2) (hb : b ∈ S) : ∃ u ∈ S, b ≠ u ∧ S = {b,u} := by
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact ⟨v, by simp, huv, rfl⟩
  · exact ⟨u, by simp, huv.symm, Finset.pair_comm _ _⟩

private theorem collection_exists {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (ε : ℝ)
    (hε : 0 < ε) (t : ℕ) : ∀ U : Finset (Fin n), U.card = t → Nonempty (Collection χ hr ε U) := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro U ht
    by_cases hregular : nearRegular χ hr ε U
    · refine ⟨⟨fun _ => ∅, U, by simp, Subset.rfl, by simp, by simp,
        ?_, hregular, by simp⟩⟩
      intro i S _ hS hn
      exact False.elim (hn (by simpa using hS))
    · unfold nearRegular at hregular
      push Not at hregular
      obtain ⟨ℓ, b, hb, hbad⟩ := hregular
      obtain ⟨j, _, hlarge⟩ := large_other_colour χ hr ε hε U b hb ℓ hbad
      let V := neighbours χ hr U b j
      have hVe : V ⊆ U.erase b := Finset.filter_subset _ _
      have hVU : V ⊆ U := hVe.trans (Finset.erase_subset b U)
      have hbV : b ∉ V := fun h => Finset.notMem_erase b U (hVe h)
      have hlt : V.card < t := by
        have h := Finset.card_le_card hVe
        rw [Finset.card_erase_of_mem hb, ht] at h
        have hpos := Finset.card_pos.mpr ⟨b,hb⟩
        omega
      obtain ⟨P⟩ := ih V.card hlt V rfl
      let A := Function.update P.spine j (insert b (P.spine j))
      have hAj : A j = insert b (P.spine j) := by simp [A]
      have hAi {i : Fin r} (h : i ≠ j) : A i = P.spine i :=
        Function.update_of_ne h _ _
      have hbspine (i : Fin r) : b ∉ P.spine i := fun h => hbV (P.spine_sub i h)
      have hbW : b ∉ P.reservoir := fun h => hbV (P.reservoir_sub h)
      refine ⟨⟨A, P.reservoir, ?_, P.reservoir_sub.trans hVU, ?_, ?_, ?_, P.regular, ?_⟩⟩
      · intro i
        by_cases h : i = j
        · subst i
          rw [hAj]
          exact Finset.insert_subset hb ((P.spine_sub j).trans hVU)
        · rw [hAi h]
          exact (P.spine_sub i).trans hVU
      · intro i k hik
        by_cases hi : i = j
        · subst i
          rw [hAj, hAi (Ne.symm hik), Finset.disjoint_insert_left]
          exact ⟨hbspine k, P.spine_disjoint j k hik⟩
        · rw [hAi hi]
          by_cases hk : k = j
          · subst k
            rw [hAj, disjoint_comm, Finset.disjoint_insert_left]
            exact ⟨hbspine i, P.spine_disjoint j i hik.symm⟩
          · rw [hAi hk]
            exact P.spine_disjoint i k hik
      · intro i
        by_cases h : i = j
        · subst i
          rw [hAj, Finset.disjoint_insert_left]
          exact ⟨hbW, P.reservoir_disjoint j⟩
        · rw [hAi h]
          exact P.reservoir_disjoint i
      · intro i
        by_cases hi : i = j
        · subst i
          rw [hAj]
          intro S hS hsub hnot
          rw [Finset.insert_union] at hsub
          by_cases hbS : b ∈ S
          · obtain ⟨u, hu, hbu, rfl⟩ := pair_with_pivot hS hbS
            have huAW : u ∈ P.spine j ∪ P.reservoir :=
              Finset.mem_of_mem_insert_of_ne (hsub hu) hbu.symm
            have huV : u ∈ V := (Finset.mem_union.mp huAW).elim (fun hu => P.spine_sub j hu) (fun hu => P.reservoir_sub hu)
            have hcolour : colourFrom χ hr b u = j := (Finset.mem_filter.mp huV).2
            simpa [colourFrom, hbu] using hcolour
          · exact P.mono j S hS
              (fun u hu => Finset.mem_of_mem_insert_of_ne (hsub hu) (fun he => hbS (he ▸ hu))) hnot
        · rw [hAi hi]
          exact P.mono i
      · have hsum : (∑ i, (A i).card) = (∑ i, (P.spine i).card) + 1 :=
          grow_sum _ _ _ (hbspine j)
        rw [hsum, pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlarge (by positivity)).trans P.weighted_card

/-- The near-regular reservoir and monochromatic spines of Lemma 5.2 for a nonempty colour set. -/
theorem nearRegularBooks (n r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) (χ : Coloring n r) :
    ∃ (A : Fin r → Finset (Fin n)) (W : Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, Disjoint (A i) W) ∧ (∀ i, monochromaticBook χ i (A i) W) ∧
      nearRegular χ hr ε W ∧
      ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card) * (n : ℝ) ≤ (W.card : ℝ) := by
  obtain ⟨P⟩ := collection_exists χ hr ε hε _ (Finset.univ : Finset (Fin n)) rfl
  exact ⟨P.spine, P.reservoir, P.spine_disjoint, P.reservoir_disjoint, P.mono,
    P.regular, by simpa using P.weighted_card⟩

#print axioms nearRegularBooks

end MulticolourRamsey.BookPreparation

end

section -- RamseyBookBound


namespace MulticolourRamsey

open scoped BigOperators

theorem nearRegularBooksAll (n r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (χ : {S : Finset (Fin n) // S.card = 2} → Fin r) :
    ∃ (A : Fin r → Finset (Fin n)) (W : Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, Disjoint (A i) W) ∧
      (∀ (i : Fin r) (S : Finset (Fin n)) (hS : S.card = 2),
        S ⊆ A i ∪ W → ¬ S ⊆ W → χ ⟨S, hS⟩ = i) ∧
      (∀ (i : Fin r) (b : Fin n), b ∈ W →
        (1 / (r : ℝ) - ε) * (W.card : ℝ) - 1 ≤
          (((W.erase b).filter (fun u =>
            (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i)).card : ℝ)) ∧
      ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card) * (n : ℝ) ≤ (W.card : ℝ) := by
  by_cases hr : 0 < r
  · obtain ⟨A,W,hA,hAW,hmono,hreg,hsize⟩ :=
      BookPreparation.nearRegularBooks n r hr ε hε χ
    refine ⟨A,W,hA,hAW,hmono,?_,hsize⟩
    intro i b hb
    have heq : BookPreparation.neighbours χ hr W b i =
        (W.erase b).filter (fun u =>
          (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i) := by
      unfold BookPreparation.neighbours
      apply Finset.filter_congr
      intro u hu
      have hbu : b ≠ u := (Finset.ne_of_mem_erase hu).symm
      simp [BookPreparation.colourFrom, hbu]
    simpa only [heq] using hreg i b hb
  · have hz : r = 0 := by omega
    subst r
    refine ⟨fun _ => ∅, Finset.univ, ?_, ?_, ?_, ?_, by simp⟩
    all_goals intro i; exact i.elim0

#print axioms nearRegularBooksAll

end MulticolourRamsey

end

section -- RamseyIntegerThreshold


open AppliedComb.Ramsey Filter

namespace MulticolourRamsey

/-- The positive exponent in the real-valued quantitative target. -/
noncomputable def diagonalSaving (r k : ℕ) : ℝ :=
  (k : ℝ) / ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12)

/-- Slack between two exponential factors gives an integer bound in the
desired interval, with the stronger factor reserved for the colouring proof. -/
theorem integer_between_exponentials {x A : ℝ} (hx : 1 ≤ x)
    (hscale : Real.exp (2 * x) ≤ A) :
    ∃ N : ℕ, 0 < N ∧ Real.exp (-(2 * x)) * A ≤ (N : ℝ) ∧
      (N : ℝ) ≤ Real.exp (-x) * A := by
  let a := Real.exp (-(2 * x)) * A
  let b := Real.exp (-x) * A
  have ha : 1 ≤ a := by
    calc
      1 = Real.exp (-(2 * x)) * Real.exp (2 * x) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ a := mul_le_mul_of_nonneg_left hscale (Real.exp_nonneg _)
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hab : 2 * a ≤ b := by
    calc
      2 * a ≤ Real.exp x * a := mul_le_mul_of_nonneg_right hex (by linarith)
      _ = b := by
        unfold a b
        rw [← mul_assoc, ← Real.exp_add, show x + -(2 * x) = -x by ring]
  have hb : 0 ≤ b := by linarith
  have hn : a ≤ (⌊b⌋₊ : ℝ) := by
    have hnear := Nat.lt_floor_add_one b
    linarith
  have hnpos : 0 < (⌊b⌋₊ : ℝ) := lt_of_lt_of_le zero_lt_one (ha.trans hn)
  exact ⟨⌊b⌋₊, by exact_mod_cast hnpos, hn, Nat.floor_le hb⟩

theorem explicit_integer_threshold (r k : ℕ) (hr : 2 ≤ r)
    (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    ∃ N : ℕ, 0 < N ∧ Real.exp (-(2 * diagonalSaving r k)) * (r : ℝ) ^ (r*k) ≤ (N : ℝ) ∧
      (N : ℝ) ≤ Real.exp (-diagonalSaving r k) * (r : ℝ) ^ (r*k) := by
  let D := (2 : ℝ) ^ 160 * (r : ℝ) ^ 12
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
  have hD4 : 4 ≤ D := by
    calc
      (4 : ℝ) ≤ 2 ^ 160 := by norm_num
      _ ≤ D := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr1)
  have hDpos : 0 < D := by linarith
  have hDk : D ≤ (k : ℝ) := by
    have hreal : (2 : ℝ) ^ 200 * (r : ℝ) ^ 20 ≤ (k : ℝ) := by exact_mod_cast hk
    refine le_trans ?_ hreal
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide))
      (pow_le_pow_right₀ hr1 (by decide)) (by positivity) (by positivity)
  have hx : 1 ≤ diagonalSaving r k := by
    change 1 ≤ (k : ℝ) / D
    exact (le_div_iff₀ hDpos).mpr (by simpa using hDk)
  apply integer_between_exponentials hx
  have hcost : 2 * diagonalSaving r k ≤ (k : ℝ) / 2 := by
    have hquarter : (k : ℝ) / D ≤ (k : ℝ) / 4 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) hD4
    change 2 * ((k : ℝ) / D) ≤ (k : ℝ) / 2
    linarith
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    convert (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)) using 1 <;> norm_num
  have hbase : Real.exp ((1 : ℝ) / 2) ≤ (r : ℝ) := by
    calc
      Real.exp ((1 : ℝ) / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ (r : ℝ) := hr2
  have hrk : k ≤ r * k := Nat.le_mul_of_pos_left k (by omega)
  calc
    Real.exp (2 * diagonalSaving r k) ≤ Real.exp ((k : ℝ) / 2) :=
      Real.exp_le_exp.mpr hcost
    _ = (Real.exp ((1 : ℝ) / 2)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (r : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) hbase _
    _ ≤ (r : ℝ) ^ (r * k) := pow_le_pow_right₀ hr1 hrk

/-- Any proof at the stronger real threshold proves the exact paper bound
for the natural-valued Ramsey number. -/
theorem diagonal_of_integer_coloring_bound (r k : ℕ) (hr : 2 ≤ r)
    (hk : 2 ^ 200 * r ^ 20 ≤ k)
    (hcolor : ∀ n : ℕ,
      Real.exp (-(2 * diagonalSaving r k)) * (r : ℝ) ^ (r * k) ≤ (n : ℝ) →
      ∀ χ : {S : Finset (Fin n) // S.card = 2} → Fin r,
        ∃ i : Fin r, ∃ H : Finset (Fin n), H.card = k ∧
          ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ H → χ ⟨S, hS⟩ = i) :
    (hypergraphRamseyNumber 2 r (fun _ => k) : ℝ) ≤
      Real.exp (-diagonalSaving r k) * (r : ℝ) ^ (r * k) := by
  obtain ⟨N, hNpos, hlo, hhi⟩ := explicit_integer_threshold r k hr hk
  have hram : IsHypergraphRamseyBound 2 r (fun _ => k) N := by
    intro n hn χ
    exact hcolor n (hlo.trans (by exact_mod_cast hn)) χ
  have hR : hypergraphRamseyNumber 2 r (fun _ => k) ≤ N := by
    unfold hypergraphRamseyNumber
    exact Nat.sInf_le ⟨hNpos, hram⟩
  exact (Nat.cast_le.mpr hR).trans hhi

/-- The live explicit estimate implies the stated eventual estimate. -/
theorem eventual_of_explicit (r : ℕ) (hr : 2 ≤ r)
    (hquant : ∀ k : ℕ, 2 ^ 200 * r ^ 20 ≤ k →
      (hypergraphRamseyNumber 2 r (fun _ => k) : ℝ) ≤
        Real.exp (-diagonalSaving r k) * (r : ℝ) ^ (r * k)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
      (hypergraphRamseyNumber 2 r (fun _ => k) : ℝ) ≤
        Real.exp (-δ * (k : ℝ)) * (r : ℝ) ^ (r * k) := by
  have hpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  refine ⟨1 / ((2 : ℝ)^160 * (r : ℝ)^12), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 200 * r ^ 20)] with k hk
  convert hquant k hk using 3 <;> unfold diagonalSaving <;> ring

end MulticolourRamsey

#print axioms MulticolourRamsey.integer_between_exponentials
#print axioms MulticolourRamsey.explicit_integer_threshold
#print axioms MulticolourRamsey.diagonal_of_integer_coloring_bound
#print axioms MulticolourRamsey.eventual_of_explicit

end

section -- RamseySpineParameters


/-!
Numerical parameters from Balister, Bollobás, Campos, Griffiths, Hurley, Morris,
Sahasrabudhe and Tiba, "Upper bounds for multicolour Ramsey numbers",
arXiv:2410.17197v2, §5, Theorem 5.1, pp. 14–15.

The spine length is an integer quotient. The proofs allow twice the paper's
loss in the input vertex count to accommodate a natural-number threshold.
-/

namespace MulticolourRamsey.Spine

noncomputable def epsilon (r : ℕ) : ℝ := 1 / ((2 : ℝ) ^ 50 * (r : ℝ) ^ 4)

noncomputable def delta (r : ℕ) : ℝ := 1 / ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12)

def mu (r : ℕ) : ℕ := 2 ^ 30 * r ^ 3

noncomputable def density (r : ℕ) : ℝ := 1 / (r : ℝ) - 2 * epsilon r

def length (r k : ℕ) : ℕ := k / (2 ^ 40 * r ^ 3)

noncomputable def cost (r : ℕ) : ℝ := ((2 : ℝ) ^ 13 * (r : ℝ) ^ 3) / (mu r : ℝ) ^ 2

theorem length_bounds (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    k / ((2 : ℝ) ^ 41 * (r : ℝ) ^ 3) ≤ (length r k : ℝ) ∧
      (length r k : ℝ) ≤ k / ((2 : ℝ) ^ 40 * (r : ℝ) ^ 3) := by
  let d : ℕ := 2 ^ 40 * r ^ 3
  have hrp : 0 < r := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  have hdreal : (d : ℝ) = (2 : ℝ) ^ 40 * (r : ℝ) ^ 3 := by
    unfold d
    push_cast
    norm_num
  have hdk : d ≤ k := by
    apply le_trans _ hk
    dsimp [d]
    have : 1 ≤ r := by omega
    gcongr <;> norm_num
  have ht : 1 ≤ k / d := (Nat.le_div_iff_mul_le hd).2 (by simpa using hdk)
  have hlow : k ≤ d * (k / d) * 2 := by
    calc
      k ≤ d * (k / d + 1) := (Nat.lt_mul_div_succ k hd).le
      _ ≤ d * (k / d + k / d) := Nat.mul_le_mul_left _ (by omega)
      _ = d * (k / d) * 2 := by ring
  have hupr : (d : ℝ) * (length r k : ℝ) ≤ (k : ℝ) := by
    change (d : ℝ) * ((k / d : ℕ) : ℝ) ≤ (k : ℝ)
    exact_mod_cast Nat.mul_div_le k d
  have hlowr : (k : ℝ) ≤ (d : ℝ) * (length r k : ℝ) * 2 := by
    change (k : ℝ) ≤ (d : ℝ) * ((k / d : ℕ) : ℝ) * 2
    exact_mod_cast hlow
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    rw [hdreal] at hlowr
    calc
      (k : ℝ) ≤ ((2 : ℝ) ^ 40 * (r : ℝ) ^ 3) * (length r k : ℝ) * 2 := hlowr
      _ = (length r k : ℝ) * ((2 : ℝ) ^ 41 * (r : ℝ) ^ 3) := by ring
  · apply (le_div_iff₀ (by positivity)).2
    rwa [← hdreal, mul_comm]

theorem epsilon_mul (r : ℕ) (hr : 0 < r) :
    epsilon r * (r : ℝ) = 1 / ((2 : ℝ) ^ 50 * (r : ℝ) ^ 3) := by
  have h : (r : ℝ) ≠ 0 := by positivity
  unfold epsilon
  field_simp

theorem cost_eq (r : ℕ) (hr : 0 < r) :
    cost r = 1 / ((2 : ℝ) ^ 47 * (r : ℝ) ^ 3) := by
  have h : (r : ℝ) ≠ 0 := by positivity
  unfold cost mu
  push_cast
  field_simp
  ring

structure Parameters (r k : ℕ) : Prop where
  length_min : 3 ≤ length r k
  length_lt : length r k < k
  density_half : 1 / (2 * (r : ℝ)) ≤ density r
  density_exp : Real.exp (-3 * epsilon r * (r : ℝ)) / (r : ℝ) ≤ density r
  book_threshold : (mu r : ℝ) ^ 5 / density r ^ 2 ≤ (length r k : ℝ)
  exponent_bound : (mu r : ℝ) * (r : ℝ) * (length r k : ℝ) ≤ ((r * k : ℕ) : ℝ) / 2 ^ 10
  base_bound : (mu r : ℝ) ^ 2 / density r ≤ (r : ℝ) ^ (68 : ℕ)
  savings_bound : 2 * delta r ≤ ((length r k : ℝ) / (k : ℝ)) ^ 2 / 2 ^ 10
  pages_bound : cost r + 4 * epsilon r * (r : ℝ) ≤ (length r k : ℝ) / (8 * (k : ℝ))
  epsilon_bound : epsilon r * (k : ℝ) ≤ (length r k : ℝ)
  epsilon_le : epsilon r ≤ 1 / 4

set_option maxHeartbeats 1600000 in
theorem parameters (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    Parameters r k := by
  have hrp : 0 < r := by omega
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrOne : (1 : ℝ) ≤ (r : ℝ) := by linarith
  have hkR : (2 : ℝ) ^ 200 * (r : ℝ) ^ 20 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hkR
  obtain ⟨hlow, hupp⟩ := length_bounds r k hr hk
  have hlarge : (2 : ℝ) ^ 159 * (r : ℝ) ^ 17 ≤ (length r k : ℝ) := by
    apply le_trans _ hlow
    apply (le_div_iff₀ (by positivity)).2
    calc
      (2 : ℝ) ^ 159 * (r : ℝ) ^ 17 * (2 ^ 41 * (r : ℝ) ^ 3) =
          (2 : ℝ) ^ 200 * (r : ℝ) ^ 20 := by ring
      _ ≤ (k : ℝ) := hkR
  have hthree : (3 : ℝ) ≤ (length r k : ℝ) := by
    apply le_trans _ hlarge
    have h : (1 : ℝ) ≤ (r : ℝ) ^ 17 := one_le_pow₀ hrOne
    nlinarith
  have hlt : (length r k : ℝ) < (k : ℝ) := by
    apply lt_of_le_of_lt hupp
    apply (div_lt_iff₀ (by positivity)).2
    have hpow : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hrOne
    exact lt_mul_of_one_lt_right hkPos (by nlinarith)
  have heps : 0 ≤ epsilon r := by unfold epsilon; positivity
  let x : ℝ := epsilon r * (r : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg heps hrPos.le
  have hx : x ≤ 1 / 6 := by
    rw [show x = _ from epsilon_mul r hrp]
    apply (div_le_iff₀ (by positivity)).2
    have hpow : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hrOne
    nlinarith
  have hquarter : x ≤ 1 / 4 := by linarith
  have hpform : density r = (1 - 2 * x) / (r : ℝ) := by
    unfold density x
    field_simp
  have hhalf : 1 / (2 * (r : ℝ)) ≤ density r := by
    rw [hpform, show 1 / (2 * (r : ℝ)) = (1 / 2) / (r : ℝ) by ring]
    exact (div_le_div_iff_of_pos_right hrPos).2 (by linarith)
  have hp : 0 < density r := lt_of_lt_of_le (by positivity) hhalf
  have hexp : Real.exp (-3 * x) ≤ 1 - 2 * x := by
    rw [show -3 * x = -(3 * x) by ring, Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).2
    have h : (3 * x + 1) * (1 - 2 * x) ≤
        Real.exp (3 * x) * (1 - 2 * x) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith)
    have hsquare := mul_nonneg hx0 (show 0 ≤ 1 - 6 * x by linarith)
    nlinarith
  have hpinv : 1 / density r ≤ 2 * (r : ℝ) := by
    apply (div_le_iff₀ hp).2
    have h := (div_le_iff₀ (show 0 < 2 * (r : ℝ) by positivity)).1 hhalf
    simpa [mul_comm] using h
  have hmu : (mu r : ℝ) = (2 : ℝ) ^ 30 * (r : ℝ) ^ 3 := by
    unfold mu
    push_cast
    norm_num
  have hRatio : 1 / ((2 : ℝ) ^ 41 * (r : ℝ) ^ 3) ≤ (length r k : ℝ) / (k : ℝ) := by
    apply (le_div_iff₀ hkPos).2
    simpa [div_eq_mul_inv, mul_comm] using hlow
  have hratioSq :
      (1 / ((2 : ℝ) ^ 41 * (r : ℝ) ^ 3)) ^ (2 : ℕ) ≤
        ((length r k : ℝ) / (k : ℝ)) ^ 2 := by gcongr
  have hsmall : 2 * delta r ≤ (1 / ((2 : ℝ) ^ 41 * (r : ℝ) ^ 3)) ^ (2 : ℕ) / 2 ^ 10 := by
    unfold delta
    have hpow : (1 : ℝ) ≤ (r : ℝ) ^ 6 := one_le_pow₀ hrOne
    field_simp
    ring_nf
    nlinarith
  refine ⟨by exact_mod_cast hthree, by exact_mod_cast hlt, hhalf, ?_, ?_, ?_, ?_,
    hsmall.trans ((div_le_div_iff_of_pos_right (by positivity)).2 hratioSq), ?_, ?_, ?_⟩
  · rw [hpform]
    apply (div_le_div_iff_of_pos_right hrPos).2
    simpa [x, mul_assoc] using hexp
  · calc
      (mu r : ℝ) ^ 5 / density r ^ 2 =
          (mu r : ℝ) ^ 5 * (1 / density r) ^ 2 := by ring
      _ ≤ (mu r : ℝ) ^ 5 * (2 * (r : ℝ)) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ 152 * (r : ℝ) ^ 17 := by rw [hmu]; ring
      _ ≤ (2 : ℝ) ^ 159 * (r : ℝ) ^ 17 := by gcongr <;> norm_num
      _ ≤ (length r k : ℝ) := hlarge
  · push_cast
    calc
      (mu r : ℝ) * (r : ℝ) * (length r k : ℝ) ≤
          (mu r : ℝ) * (r : ℝ) * ((k : ℝ) / (2 ^ 40 * (r : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left hupp (by positivity)
      _ = (r : ℝ) * (k : ℝ) / 2 ^ 10 := by rw [hmu]; field_simp
  · calc
      (mu r : ℝ) ^ 2 / density r = (mu r : ℝ) ^ 2 * (1 / density r) := by ring
      _ ≤ (mu r : ℝ) ^ 2 * (2 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hpinv (by positivity)
      _ = (2 : ℝ) ^ 61 * (r : ℝ) ^ 7 := by rw [hmu]; ring
      _ ≤ (r : ℝ) ^ 61 * (r : ℝ) ^ 7 := by gcongr
      _ = (r : ℝ) ^ 68 := by ring
  · have h := (div_le_div_iff_of_pos_right (show (0 : ℝ) < 8 by norm_num)).2 hRatio
    rw [cost_eq r hrp, show 4 * epsilon r * (r : ℝ) = 4 * x by ring, show x = _ from epsilon_mul r hrp]
    calc
      1 / ((2 : ℝ) ^ 47 * (r : ℝ) ^ 3) +
          4 * (1 / ((2 : ℝ) ^ 50 * (r : ℝ) ^ 3)) ≤
          (1 / ((2 : ℝ) ^ 41 * (r : ℝ) ^ 3)) / 8 := by
        have hpos : 0 ≤ 1 / (r : ℝ) ^ 3 := by positivity
        calc
          _ = (1 / (2 : ℝ) ^ 47 + 4 / (2 : ℝ) ^ 50) * (1 / (r : ℝ) ^ 3) := by ring
          _ ≤ (1 / (2 : ℝ) ^ 41 / 8) * (1 / (r : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
          _ = _ := by ring
      _ ≤ ((length r k : ℝ) / (k : ℝ)) / 8 := h
      _ = (length r k : ℝ) / (8 * (k : ℝ)) := by ring
  · apply le_trans _ hlow
    unfold epsilon
    rw [div_eq_mul_inv (k : ℝ), mul_comm (k : ℝ), ← one_div]
    refine mul_le_mul_of_nonneg_right ?_ hkPos.le
    apply one_div_le_one_div_of_le (by positivity)
    gcongr <;> norm_num
  · calc
      epsilon r ≤ epsilon r * (r : ℝ) := le_mul_of_one_le_right heps hrOne
      _ ≤ 1 / 4 := hquarter

theorem density_pos (r : ℕ) {k : ℕ} (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    0 < density r := by
  have hrPos : 0 < r := by omega
  exact lt_of_lt_of_le (by positivity) (parameters r k hr hk).density_half

theorem mu_min (r : ℕ) : 2 ^ 10 * r ^ 3 ≤ mu r := by
  unfold mu
  gcongr <;> norm_num

theorem double_delta_le_epsilon_cubed (r : ℕ) (hr : 2 ≤ r) :
    2 * delta r ≤ epsilon r ^ 3 / 2 := by
  have hrPos : 0 < r := by omega
  unfold delta epsilon
  have hnonneg : 0 ≤ 1 / (r : ℝ) ^ 12 := by positivity
  calc
    2 * (1 / ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12)) =
        (2 / (2 : ℝ) ^ 160) * (1 / (r : ℝ) ^ 12) := by ring
    _ ≤ (1 / (2 : ℝ) ^ 150 / 2) * (1 / (r : ℝ) ^ 12) :=
      mul_le_mul_of_nonneg_right (by norm_num) hnonneg
    _ = (1 / ((2 : ℝ) ^ 50 * (r : ℝ) ^ 4)) ^ 3 / 2 := by ring

#print axioms epsilon
#print axioms delta
#print axioms mu
#print axioms density
#print axioms length
#print axioms cost
#print axioms Parameters
#print axioms density_pos
#print axioms mu_min
#print axioms double_delta_le_epsilon_cubed
#print axioms length_bounds
#print axioms epsilon_mul
#print axioms cost_eq
#print axioms parameters

end MulticolourRamsey.Spine

end

section -- RamseySpineBudget


/-!
The small-spine branch of the proof of Theorem 5.1 in
Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba,
arXiv:2410.17197v2, §5, pp. 14–15.
-/

namespace MulticolourRamsey.Spine

noncomputable def shrink (r : ℕ) : ℝ := (1 + epsilon r) / (r : ℝ)

noncomputable def initialBudget (r k : ℕ) : ℝ :=
  Real.exp (-(2 * delta r * (k : ℝ))) * (r : ℝ) ^ (r * k)

private theorem log_half_le (r : ℕ) (hr : 2 ≤ r) :
    1 / 2 ≤ Real.log (r : ℝ) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hinv : (r : ℝ)⁻¹ ≤ 1 / 2 := by
    apply (inv_le_iff_one_le_mul₀' hrPos).2
    linarith
  linarith [Real.one_sub_inv_le_log_of_pos hrPos]

private theorem exp_mul_nat_eq (a : ℝ) (n : ℕ) :
    Real.exp (a * (n : ℝ)) = Real.exp a ^ n := by
  rw [Real.exp_mul, Real.rpow_natCast]

private theorem pow_nat_eq_exp (x : ℝ) (hx : 0 < x) (n : ℕ) :
    x ^ n = Real.exp (Real.log x * (n : ℝ)) := by
  rw [exp_mul_nat_eq, Real.exp_log hx]

private theorem reciprocal_le_shrink (r : ℕ) (hr : 2 ≤ r) :
    1 / (r : ℝ) ≤ shrink r := by
  have h : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  apply (div_le_div_iff_of_pos_right h).2
  have : 0 ≤ epsilon r := by unfold epsilon; positivity
  linarith

theorem reservoir_power (r k s J : ℕ) (W : ℝ) (hr : 2 ≤ r)
    (hgap : (k : ℝ) / 2 ≤ ((r * k : ℕ) : ℝ) - ((J + s : ℕ) : ℝ))
    (hW : shrink r ^ s * initialBudget r k ≤ W) :
    (r : ℝ) ^ J ≤ W := by
  have hrTwo : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hδ : 2 * delta r ≤ 1 / 4 := by
    unfold delta
    have hpow : (1 : ℝ) ≤ (r : ℝ) ^ 12 := one_le_pow₀ (by linarith)
    field_simp
    nlinarith
  have he : Real.log (r : ℝ) * ((J + s : ℕ) : ℝ) ≤
      -(2 * delta r * (k : ℝ)) + Real.log (r : ℝ) * ((r * k : ℕ) : ℝ) := by
    have hnonneg : 0 ≤ ((r * k : ℕ) : ℝ) - ((J + s : ℕ) : ℝ) := by linarith
    have hpay := mul_le_mul_of_nonneg_right hδ hk0
    have hlo := mul_le_mul_of_nonneg_right (log_half_le r hr) hnonneg
    linarith
  have hpow : (r : ℝ) ^ (J + s) ≤ initialBudget r k := by
    unfold initialBudget
    rw [pow_nat_eq_exp _ hrPos (J + s), pow_nat_eq_exp _ hrPos (r * k), ← Real.exp_add]
    exact Real.exp_le_exp.mpr he
  calc
    (r : ℝ) ^ J ≤ (1 / (r : ℝ)) ^ s * initialBudget r k := by
      rw [div_pow, one_pow, div_mul_eq_mul_div₀, one_mul]
      apply (le_div_iff₀ (pow_pos hrPos _)).2
      rwa [← pow_add]
    _ ≤ shrink r ^ s * initialBudget r k := by
      have hbase := reciprocal_le_shrink r hr
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _)
        (by unfold initialBudget; positivity)
    _ ≤ W := hW

private theorem shrink_exponent_bound (r k s : ℕ) (hr : 2 ≤ r)
    (hk : 2 ^ 200 * r ^ 20 ≤ k) (hs : (s : ℝ) ≤ epsilon r ^ 2 * (k : ℝ)) :
    (s : ℝ) ≤ (k : ℝ) / 16 := by
  have heps : 0 ≤ epsilon r := by unfold epsilon; positivity
  have hesq : epsilon r ^ 2 ≤ 1 / 16 := by
    calc
      epsilon r ^ 2 ≤ (1 / 4 : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ heps (parameters r k hr hk).epsilon_le 2
      _ = 1 / 16 := by norm_num
  linarith [mul_le_mul_of_nonneg_right hesq (show (0 : ℝ) ≤ (k : ℝ) by positivity)]

set_option maxHeartbeats 1400000 in
theorem spine_reservoir (r k s : ℕ) (W : ℝ) (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k)
    (hs : (s : ℝ) ≤ epsilon r ^ 2 * (k : ℝ))
    (hW : shrink r ^ s * initialBudget r k ≤ W) :
    ((mu r : ℝ) ^ 2 / density r) ^ (mu r * r * length r k) ≤ W := by
  have hp := parameters r k hr hk
  have hrTwo : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hkr : (k : ℝ) ≤ ((r * k : ℕ) : ℝ) := by
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hs' := shrink_exponent_bound r k s hr hk hs
  let M : ℕ := mu r * r * length r k
  have hM : (M : ℝ) ≤ ((r * k : ℕ) : ℝ) / 2 ^ 10 := by
    simpa [M] using hp.exponent_bound
  have hgap : (k : ℝ) / 2 ≤ ((r * k : ℕ) : ℝ) - ((68 * M + s : ℕ) : ℝ) := by
    push_cast
    push_cast at hM hkr
    linarith
  calc
    ((mu r : ℝ) ^ 2 / density r) ^ M ≤ ((r : ℝ) ^ (68 : ℕ)) ^ M := by
      have hpPos := density_pos r hr hk
      exact pow_le_pow_left₀ (by positivity) hp.base_bound _
    _ = (r : ℝ) ^ (68 * M) := (pow_mul _ _ _).symm
    _ ≤ W := reservoir_power r k s _ W hr hgap hW

theorem enough_for_degree (r k s : ℕ) (W : ℝ) (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k)
    (hs : (s : ℝ) ≤ epsilon r ^ 2 * (k : ℝ))
    (hW : shrink r ^ s * initialBudget r k ≤ W) :
    1 ≤ epsilon r * W := by
  have hrTwo : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hkR : (2 : ℝ) ^ 200 * (r : ℝ) ^ 20 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkBig : (128 : ℝ) ≤ (k : ℝ) := by
    have hrpow : (1 : ℝ) ≤ (r : ℝ) ^ 20 := one_le_pow₀ (by linarith)
    nlinarith
  have hs' := shrink_exponent_bound r k s hr hk hs
  have hkr : (k : ℝ) ≤ ((r * k : ℕ) : ℝ) := by
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hgap : (k : ℝ) / 2 ≤ ((r * k : ℕ) : ℝ) - ((54 + s : ℕ) : ℝ) := by
    push_cast
    push_cast at hkr
    linarith
  unfold epsilon
  rw [div_mul_eq_mul_div₀, one_mul]
  apply (le_div_iff₀ (by positivity)).2
  rw [one_mul]
  calc
    (2 : ℝ) ^ 50 * (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 50 * (r : ℝ) ^ 4 := by gcongr
    _ = (r : ℝ) ^ 54 := by ring
    _ ≤ W := reservoir_power r k s 54 W hr hgap hW

theorem epsilon_inv_le_reservoir (r k s : ℕ) (W : ℝ) (hr : 2 ≤ r)
    (hk : 2 ^ 200 * r ^ 20 ≤ k) (hs : (s : ℝ) ≤ epsilon r ^ 2 * (k : ℝ))
    (hW : shrink r ^ s * initialBudget r k ≤ W) :
    (epsilon r)⁻¹ ≤ W := by
  have hrPos : 0 < r := by omega
  have heps : 0 < epsilon r := by unfold epsilon; positivity
  exact (inv_le_iff_one_le_mul₀' heps).2 (enough_for_degree r k s W hr hk hs hW)

set_option maxHeartbeats 1400000 in
theorem pages_reservoir (r k s : ℕ) (m W : ℝ) (hr : 2 ≤ r)
    (hk : 2 ^ 200 * r ^ 20 ≤ k)
    (hs : (s : ℝ) ≤ epsilon r ^ 2 * (k : ℝ)) (hm0 : 0 ≤ m)
    (hm : m ≤ Real.exp (-((length r k : ℝ) ^ 2 / (6 * (k : ℝ)))) *
      (r : ℝ) ^ (r * k - length r k))
    (hW : shrink r ^ s * initialBudget r k ≤ W) :
    (Real.exp (cost r) / density r) ^ length r k * m ≤ W := by
  have hp := parameters r k hr hk
  have hrTwo : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hp.length_lt)
  have hpPos : 0 < density r := lt_of_lt_of_le (by positivity) hp.density_half
  have hlog0 : 0 ≤ Real.log (r : ℝ) := by linarith [log_half_le r hr]
  have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hrPos]
  have heps : 0 ≤ epsilon r := by unfold epsilon; positivity
  let t := length r k
  let a := epsilon r * (r : ℝ)
  have ht : t ≤ r * k := by
    exact hp.length_lt.le.trans (Nat.le_mul_of_pos_left k (by omega))
  have hst : (s : ℝ) ≤ epsilon r * (t : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hp.epsilon_bound heps
    nlinarith
  have hq : Real.exp (-(a * (t : ℝ))) ≤ shrink r ^ s := by
    have hlogs : Real.log (r : ℝ) * (s : ℝ) ≤ a * (t : ℝ) := by
      calc
        Real.log (r : ℝ) * (s : ℝ) ≤ (r : ℝ) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right hlogr (by positivity)
        _ ≤ (r : ℝ) * (epsilon r * (t : ℝ)) := mul_le_mul_of_nonneg_left hst hrPos.le
        _ = a * (t : ℝ) := by dsimp [a]; ring
    calc
      Real.exp (-(a * (t : ℝ))) ≤ Real.exp (-(Real.log (r : ℝ) * (s : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg hlogs)
      _ = (1 / (r : ℝ)) ^ s := by
        rw [Real.exp_neg, ← pow_nat_eq_exp _ hrPos s, div_pow, one_pow, one_div]
      _ ≤ shrink r ^ s := pow_le_pow_left₀ (by positivity) (reciprocal_le_shrink r hr) _
  have hdens : Real.exp (-(3 * a)) ≤ density r * (r : ℝ) := by
    have h := (div_le_iff₀ hrPos).1 hp.density_exp
    rw [show -3 * epsilon r * (r : ℝ) = -(3 * a) by dsimp [a]; ring] at h
    exact h
  have hinv : 1 / density r ≤ Real.exp (3 * a) * (r : ℝ) := by
    apply (div_le_iff₀ hpPos).2
    calc
      (1 : ℝ) = Real.exp (3 * a) * Real.exp (-(3 * a)) := by
        rw [← Real.exp_add]
        simp
      _ ≤ Real.exp (3 * a) * (density r * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hdens (Real.exp_pos _).le
      _ = Real.exp (3 * a) * (r : ℝ) * density r := by ring
  have hbase : Real.exp (cost r) / density r ≤
      Real.exp (cost r + 3 * a) * (r : ℝ) := by
    calc
      Real.exp (cost r) / density r = Real.exp (cost r) * (1 / density r) := by ring
      _ ≤ Real.exp (cost r) * (Real.exp (3 * a) * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
      _ = Real.exp (cost r + 3 * a) * (r : ℝ) := by rw [Real.exp_add, mul_assoc]
  have hδ : 2 * delta r * (k : ℝ) ≤ (t : ℝ) ^ 2 / (2 ^ 10 * (k : ℝ)) := by
    calc
      _ ≤ (((t : ℝ) / (k : ℝ)) ^ 2 / 2 ^ 10) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hp.savings_bound hkPos.le
      _ = _ := by field_simp
  have hpayout : (cost r + 4 * a) * (t : ℝ) ≤ (t : ℝ) ^ 2 / (8 * (k : ℝ)) := by
    have hb : cost r + 4 * a ≤ (t : ℝ) / (8 * (k : ℝ)) := by
      simpa [a, mul_assoc] using hp.pages_bound
    calc
      _ ≤ ((t : ℝ) / (8 * (k : ℝ))) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have he : (cost r + 3 * a) * (t : ℝ) - ((t : ℝ) ^ 2 / (6 * (k : ℝ))) ≤
      -(a * (t : ℝ)) - 2 * delta r * (k : ℝ) := by
    have hnonneg : 0 ≤ (t : ℝ) ^ 2 / (k : ℝ) := by positivity
    have hδ' :
        2 * delta r * (k : ℝ) ≤ ((t : ℝ) ^ 2 / (k : ℝ)) / 1024 := by
      convert hδ using 1 <;> ring
    have hs' : (cost r + 4 * a) * (t : ℝ) ≤ ((t : ℝ) ^ 2 / (k : ℝ)) / 8 := by
      convert hpayout using 1 <;> ring
    have heq : (t : ℝ) ^ 2 / (6 * (k : ℝ)) = ((t : ℝ) ^ 2 / (k : ℝ)) / 6 := by ring
    rw [heq]
    linarith
  have hm' : m ≤ Real.exp (-((t : ℝ) ^ 2 / (6 * (k : ℝ)))) *
      (r : ℝ) ^ (r * k - t) := hm
  calc
    (Real.exp (cost r) / density r) ^ t * m ≤
        (Real.exp (cost r + 3 * a) * (r : ℝ)) ^ t * m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) hm0
    _ ≤ (Real.exp (cost r + 3 * a) * (r : ℝ)) ^ t *
        (Real.exp (-((t : ℝ) ^ 2 / (6 * (k : ℝ)))) * (r : ℝ) ^ (r * k - t)) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = Real.exp ((cost r + 3 * a) * (t : ℝ) - ((t : ℝ) ^ 2 / (6 * (k : ℝ)))) *
        (r : ℝ) ^ (r * k) := by
      have hpow : (r : ℝ) ^ t * (r : ℝ) ^ (r * k - t) = (r : ℝ) ^ (r * k) := by
        rw [← pow_add, show t + (r * k - t) = r * k by omega]
      rw [mul_pow, ← exp_mul_nat_eq, sub_eq_add_neg, Real.exp_add, ← hpow]
      ring
    _ ≤ Real.exp (-(a * (t : ℝ)) - 2 * delta r * (k : ℝ)) * (r : ℝ) ^ (r * k) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)
    _ = Real.exp (-(a * (t : ℝ))) * initialBudget r k := by
      unfold initialBudget
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ shrink r ^ s * initialBudget r k :=
      mul_le_mul_of_nonneg_right hq (by unfold initialBudget; positivity)
    _ ≤ W := hW

#print axioms shrink
#print axioms initialBudget
#print axioms log_half_le
#print axioms exp_mul_nat_eq
#print axioms pow_nat_eq_exp
#print axioms reciprocal_le_shrink
#print axioms reservoir_power
#print axioms shrink_exponent_bound
#print axioms enough_for_degree
#print axioms epsilon_inv_le_reservoir
#print axioms spine_reservoir
#print axioms pages_reservoir

end MulticolourRamsey.Spine

end

section -- RamseyMainReduction


open Finset AppliedComb.Ramsey
open scoped BigOperators

namespace MulticolourRamsey

/-- The special case X = Y_i = W of the monochromatic book theorem, using
the platform's colouring of two-element finite sets. -/
def CommonReservoirBookTheorem (r : ℕ) : Prop :=
  ∀ (n : ℕ) (χ : FinishColoring n r) (W : Finset (Fin n))
    (p μ : ℝ) (t m : ℕ),
    0 < p → 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ → μ ^ 5 / p ^ 2 ≤ (t : ℝ) →
    (∀ (i : Fin r) (b : Fin n), b ∈ W →
      p * (W.card : ℝ) ≤
        (((W.erase b).filter (fun u =>
          (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i)).card : ℝ)) →
    (μ ^ 2 / p) ^ (μ * (r : ℝ) * (t : ℝ)) ≤ (W.card : ℝ) →
    (Real.exp (2 ^ 13 * (r : ℝ) ^ 3 / μ ^ 2) / p) ^ t * (m : ℝ) ≤ (W.card : ℝ) →
    ∃ (j : Fin r) (T V : Finset (Fin n)), T.card = t ∧ V.card = m ∧ Disjoint T V ∧
      ∀ (S : Finset (Fin n)) (hS : S.card = 2),
        S ⊆ T ∪ V → ¬ S ⊆ V → χ ⟨S, hS⟩ = j

theorem finish_one_book {r n k t : ℕ} (hr : 2 ≤ r) (χ : FinishColoring n r)
    (j : Fin r) (T V : Finset (Fin n))
    (ht : T.card = t) (hd : Disjoint T V)
    (hbook : ∀ (S : Finset (Fin n)) (hS : S.card = 2),
      S ⊆ T ∪ V → ¬ S ⊆ V → χ ⟨S, hS⟩ = j)
    (hV : hypergraphRamseyNumber 2 r (Recurrence.shortenedTargets k t j) ≤ V.card) :
    ∃ (i : Fin r) (H : Finset (Fin n)), H.card = k ∧
      ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ H → χ ⟨S, hS⟩ = i := by
  let A : Fin r → Finset (Fin n) := fun i => if i = j then T else ∅
  have heq : (fun i => k - (A i).card) = Recurrence.shortenedTargets k t j := by
    funext i
    by_cases h : i = j <;> simp [Recurrence.shortenedTargets, A, h, ht]
  apply clique_of_books hr χ A V _ _ (heq.symm ▸ hV)
  · intro i
    by_cases h : i = j <;> simp [A, h, hd]
  · intro i S hS hA hV'
    by_cases h : i = j
    · subst i
      exact hbook S hS (by simpa [A] using hA) hV'
    · exact (hV' (by simpa [A, h] using hA)).elim

/-- Use one natural page count that suffices for every possible book colour.
Taking a finite maximum permits this without a separate colour-permutation lemma. -/
noncomputable def pageCount (r k t : ℕ) : ℕ :=
  Finset.univ.sup fun j : Fin r => hypergraphRamseyNumber 2 r (Recurrence.shortenedTargets k t j)

theorem pageCount_suffices (r k t : ℕ) (j : Fin r) :
    hypergraphRamseyNumber 2 r (Recurrence.shortenedTargets k t j) ≤ pageCount r k t := by
  unfold pageCount
  exact Finset.le_sup
    (f := fun j : Fin r => hypergraphRamseyNumber 2 r (Recurrence.shortenedTargets k t j))
    (Finset.mem_univ j)

theorem pageCount_bound (r k t : ℕ) (hr : 2 ≤ r) (ht : 3 ≤ t) (htk : t ≤ k) :
    (pageCount r k t : ℝ) ≤ Real.exp (-((t : ℝ) ^ 2 / (6 * (k : ℝ)))) *
      (r : ℝ) ^ (r * k - t) := by
  have H : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ H
    (fun j : Fin r => hypergraphRamseyNumber 2 r (Recurrence.shortenedTargets k t j))
  unfold pageCount
  rw [hj]
  refine (Appendix.shortened_ramsey_le r k t hr ht htk j).trans ?_
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp : (0 : ℝ) < (3 * (r : ℝ) * (k : ℝ)) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (Nat.cast_pos.mpr (by omega))
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  apply neg_le_neg
  apply (div_le_div_iff₀ (by positivity) hp).mpr
  have hh := mul_nonneg (sub_nonneg.mpr hrR) (mul_nonneg (sq_nonneg (t : ℝ)) hkR.le)
  linarith only [hh]

open Spine in
theorem diagonal_of_common_reservoir_books (r k : ℕ) (hr : 2 ≤ r)
    (hk : 2 ^ 200 * r ^ 20 ≤ k) (hbookTheorem : CommonReservoirBookTheorem r) :
    (hypergraphRamseyNumber 2 r (fun _ => k) : ℝ) ≤
      Real.exp (-((k : ℝ) / ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12))) * (r : ℝ) ^ (r * k) := by
  have hε : 0 < epsilon r := by unfold epsilon; positivity
  have hp := parameters r k hr hk
  have hε1 : epsilon r < 1 := lt_of_le_of_lt hp.epsilon_le (by norm_num)
  have hk2 : 2 ≤ k := hp.length_min.trans hp.length_lt.le |>.trans' (by decide)
  apply diagonal_of_integer_coloring_bound r k hr hk
  intro n hn χ
  obtain ⟨A, W, _, hdisj, hbook, hnear, hsize⟩ := nearRegularBooksAll n r _ hε χ
  let s := ∑ i, (A i).card
  have hcast : (s : ℝ) = ∑ i, ((A i).card : ℝ) := by simp [s]
  have hinitial : initialBudget r k ≤ (n : ℝ) := by
    have he : 2 * delta r * (k : ℝ) = 2 * diagonalSaving r k := by
      unfold delta diagonalSaving
      ring
    simpa only [initialBudget, he] using hn
  by_cases hlarge : epsilon r ^ 2 * (k : ℝ) ≤ (s : ℝ)
  · apply clique_from_large_total_spine hr hk2 _ (2 * delta r) hε hε1
      (double_delta_le_epsilon_cubed r hr) χ A W hdisj hbook hinitial hsize
    simpa only [← hcast] using hlarge
  · have hsmall : (s : ℝ) ≤ epsilon r ^ 2 * (k : ℝ) := le_of_lt (lt_of_not_ge hlarge)
    have hlower : shrink r ^ s * initialBudget r k ≤ (W.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hinitial (by unfold shrink; positivity)).trans hsize
    have hp0 : 0 < density r := lt_of_lt_of_le (by positivity) hp.density_half
    have hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ (mu r : ℝ) := by
      unfold mu
      push_cast
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hεW : 1 ≤ epsilon r * (W.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left
        (epsilon_inv_le_reservoir r k s (W.card : ℝ) hr hk hsmall hlower) hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at h
    have hd : ∀ (i : Fin r) (b : Fin n), b ∈ W →
        density r * (W.card : ℝ) ≤
          (((W.erase b).filter (fun u =>
            (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i)).card : ℝ) := by
      intro i b hb
      have h := hnear i b hb
      unfold density
      linarith
    have hX : ((mu r : ℝ) ^ 2 / density r) ^
        ((mu r : ℝ) * (r : ℝ) * (length r k : ℝ)) ≤ (W.card : ℝ) := by
      have he : (mu r : ℝ) * (r : ℝ) * (length r k : ℝ) =
          ((mu r * r * length r k : ℕ) : ℝ) := by push_cast; rfl
      rw [he, Real.rpow_natCast]
      exact spine_reservoir r k s _ hr hk hsmall hlower
    let m := pageCount r k (length r k)
    have hY := pages_reservoir r k s (m : ℝ) (W.card : ℝ) hr hk hsmall (by positivity)
      (pageCount_bound r k _ hr hp.length_min hp.length_lt.le) hlower
    obtain ⟨j, T, V, hT, hV, hTV, hcol⟩ :=
      hbookTheorem n χ W _ _ _ m hp0 hμ hp.book_threshold hd hX hY
    exact finish_one_book hr χ j T V hT hTV hcol
      (hV ▸ pageCount_suffices r k (length r k) j)

end MulticolourRamsey

#print axioms MulticolourRamsey.finish_one_book
#print axioms MulticolourRamsey.pageCount_bound
#print axioms MulticolourRamsey.diagonal_of_common_reservoir_books

end

section -- RamseyBookFrame


namespace MulticolourRamsey.BookFrame

open Finset
open scoped BigOperators

abbrev Coloring (n r : ℕ) := {S : Finset (Fin n) // S.card = 2} → Fin r

def Link {n r : ℕ} (χ : Coloring n r) (i : Fin r) (x y : Fin n) : Prop :=
  ∃ h : x ≠ y, χ ⟨{x, y}, card_pair h⟩ = i

theorem Link.symm {n r : ℕ} {χ : Coloring n r} {i : Fin r} {x y : Fin n}
    (h : Link χ i x y) : Link χ i y x := by
  obtain ⟨hne, h⟩ := h
  refine ⟨hne.symm, ?_⟩
  exact (congrArg χ (Subtype.ext (Finset.pair_comm (α := Fin n) y x))).trans h

def colourFrom {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (x y : Fin n) : Fin r :=
  if h : x ≠ y then χ ⟨{x, y}, card_pair h⟩ else ⟨0, hr⟩

def neighbours {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (i : Fin r) (x : Fin n) :
    Finset (Fin n) :=
  (univ.erase x).filter fun y => colourFrom χ hr x y = i

theorem mem_neighbours {n r : ℕ} {χ : Coloring n r} {hr : 0 < r} {i : Fin r}
    {x y : Fin n} : y ∈ neighbours χ hr i x ↔ Link χ i x y := by
  unfold neighbours colourFrom Link
  by_cases h : x = y
  · subst y
    simp
  · have hne : y ≠ x := Ne.symm h
    simp [h, hne]

/-- One common reservoir, one page set per colour, and their existing books. -/
structure Frame {n r : ℕ} (χ : Coloring n r) (A : Fin r → Finset (Fin n))
    (X : Finset (Fin n)) (Y : Fin r → Finset (Fin n)) : Prop where
  clique : ∀ i, ∀ a ∈ A i, ∀ b ∈ A i, a ≠ b → Link χ i a b
  reservoir : ∀ j, ∀ a ∈ A j, ∀ y ∈ X, Link χ j a y
  pages : ∀ i, ∀ a ∈ A i, ∀ y ∈ Y i, Link χ i a y

theorem Frame.empty {n r : ℕ} (χ : Coloring n r) (X : Finset (Fin n))
    (Y : Fin r → Finset (Fin n)) : Frame χ (fun _ => ∅) X Y := by
  constructor <;> simp

theorem Frame.restrict {n r : ℕ} {χ : Coloring n r} {A : Fin r → Finset (Fin n)}
    {X X' : Finset (Fin n)} {Y Y' : Fin r → Finset (Fin n)}
    (F : Frame χ A X Y) (hX : X' ⊆ X) (hY : ∀ i, Y' i ⊆ Y i) :
    Frame χ A X' Y' := by
  exact ⟨F.clique, fun i a ha y hy => F.reservoir i a ha y (hX hy),
    fun i a ha y hy => F.pages i a ha y (hY i hy)⟩

theorem exists_large_colour {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (X : Finset (Fin n)) (x : Fin n) :
    ∃ i : Fin r, ((X.card : ℝ) - 1) / (r : ℝ) ≤ ((X ∩ neighbours χ hr i x).card : ℝ) := by
  classical
  let F : Fin r → Finset (Fin n) := fun i => (X.erase x).filter (fun y => colourFrom χ hr x y = i)
  have hF (i : Fin r) : X ∩ neighbours χ hr i x = F i := by
    ext y
    simp only [mem_inter, neighbours, mem_filter, mem_erase, mem_univ, and_true, F]
    tauto
  have hsum : (X.erase x).card = ∑ i, (F i).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hcard : (X.card : ℝ) - 1 ≤ ((X.erase x).card : ℝ) := by
    by_cases h : x ∈ X
    · rw [card_erase_of_mem h]
      exact le_of_eq (by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (card_pos.mpr ⟨x, h⟩)).symm)
    · simp [erase_eq_of_notMem h]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  by_contra! h
  simp only [hF] at h
  have hlt :
      (∑ i : Fin r, ((F i).card : ℝ)) < ∑ _i : Fin r, ((X.card : ℝ) - 1) / r :=
    sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) (fun i _ => h i)
  have hR : (∑ _i : Fin r, ((X.card : ℝ) - 1) / r) = (X.card : ℝ) - 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← Nat.cast_sum, ← hsum, hR] at hlt
  exact (not_lt_of_ge hcard) hlt

theorem Frame.colour_step {n r : ℕ} {χ : Coloring n r} {A : Fin r → Finset (Fin n)}
    {X X' U : Finset (Fin n)} {Y : Fin r → Finset (Fin n)}
    (F : Frame χ A X Y) (hr : 0 < r) (x : Fin n) (hx : x ∈ X) (i : Fin r)
    (hX : X' ⊆ X) (hU : U ⊆ Y i ∩ neighbours χ hr i x) :
    Frame χ (Function.update A i (insert x (A i))) (X' ∩ neighbours χ hr i x)
        (Function.update Y i U) ∧
      (X' ∩ neighbours χ hr i x).card < X.card ∧
      (insert x (A i)).card = (A i).card + 1 := by
  have hnot : x ∉ A i := fun h => (F.reservoir i x h x hx).elim fun hne _ => hne rfl
  have hsub : X' ∩ neighbours χ hr i x ⊆ X.erase x := by
    intro y hy
    have h := mem_inter.mp hy
    exact mem_erase.mpr ⟨(mem_neighbours.mp h.2).choose.symm, hX h.1⟩
  have hlt : (X' ∩ neighbours χ hr i x).card < X.card :=
    (card_le_card hsub).trans_lt (card_erase_lt_of_mem hx)
  refine ⟨⟨?_, ?_, ?_⟩, hlt, card_insert_of_notMem hnot⟩
  · intro j a ha b hb hab
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact (F.reservoir i b hb a hx).symm
      · rcases hb with rfl | hb
        · exact F.reservoir i a ha b hx
        · exact F.clique i a ha b hb hab
    · rw [Function.update_of_ne hj] at ha hb
      exact F.clique j a ha b hb hab
  · intro j a ha y hy
    have h := mem_inter.mp hy
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, mem_insert] at ha
      rcases ha with rfl | ha
      · exact mem_neighbours.mp h.2
      · exact F.reservoir i a ha y (hX h.1)
    · rw [Function.update_of_ne hj] at ha
      exact F.reservoir j a ha y (hX h.1)
  · intro j a ha y hy
    by_cases hj : j = i
    · subst j
      rw [Function.update_self] at hy
      simp only [Function.update_self, mem_insert] at ha
      have h := mem_inter.mp (hU hy)
      rcases ha with rfl | ha
      · exact mem_neighbours.mp h.2
      · exact F.pages i a ha y h.1
    · rw [Function.update_of_ne hj] at ha hy
      exact F.pages j a ha y hy

theorem exists_pair_with_pivot {n : ℕ} {b : Fin n} {S : Finset (Fin n)}
    (hS : S.card = 2) (hb : b ∈ S) : ∃ u ∈ S, b ≠ u ∧ S = {b, u} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hS
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact ⟨v, by simp, huv, rfl⟩
  · exact ⟨u, by simp, huv.symm, pair_comm _ _⟩

theorem Frame.book {n r : ℕ} {χ : Coloring n r} {A : Fin r → Finset (Fin n)}
    {X : Finset (Fin n)} {Y : Fin r → Finset (Fin n)}
    (F : Frame χ A X Y) (i : Fin r) (t m : ℕ)
    (ht : t ≤ (A i).card) (hm : m ≤ (Y i).card) :
    ∃ T V : Finset (Fin n), T.card = t ∧ V.card = m ∧ Disjoint T V ∧
      ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ T ∪ V → ¬ S ⊆ V → χ ⟨S, hS⟩ = i := by
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq ht
  obtain ⟨V, hV, hVc⟩ := exists_subset_card_eq hm
  refine ⟨T, V, hTc, hVc, disjoint_left.mpr ?_, ?_⟩
  · intro a ha hv
    obtain ⟨hne, _⟩ := F.pages i a (hT ha) a (hV hv)
    exact hne rfl
  · intro S hS hsub hnot
    have hfind : ∃ a ∈ S, a ∉ V := by
      by_contra! hall
      exact hnot hall
    obtain ⟨a, ha, haV⟩ := hfind
    have haT := (mem_union.mp (hsub ha)).resolve_right haV
    obtain ⟨b, hb, hab, rfl⟩ := exists_pair_with_pivot hS ha
    have hlink : Link χ i a b := (mem_union.mp (hsub hb)).elim
      (fun hbT => F.clique i a (hT haT) b (hT hbT) hab)
      (fun hbV => F.pages i a (hT haT) b (hV hbV))
    exact hlink.choose_spec

end MulticolourRamsey.BookFrame

end

section -- RamseyBookFrameRunStep


namespace MulticolourRamsey.BookFrame

open Finset
open scoped BigOperators

structure State (n r : ℕ) where
  spine : Fin r → Finset (Fin n)
  reservoir : Finset (Fin n)
  pages : Fin r → Finset (Fin n)

def minDegree {n : ℕ} (N : Fin n → Finset (Fin n))
    (X Y : Finset (Fin n)) : ℕ :=
  if h : X.Nonempty then X.inf' h (fun x => (N x ∩ Y).card) else Y.card

theorem minDegree_le {n : ℕ} {N : Fin n → Finset (Fin n)}
    {X Y : Finset (Fin n)} {x : Fin n} (hx : x ∈ X) :
    minDegree N X Y ≤ (N x ∩ Y).card := by
  rw [minDegree, dif_pos ⟨x, hx⟩]
  exact inf'_le _ hx

theorem minDegree_le_card {n : ℕ} (N : Fin n → Finset (Fin n)) (X Y : Finset (Fin n)) :
    minDegree N X Y ≤ Y.card := by
  by_cases hx : X.Nonempty
  · obtain ⟨x, hx⟩ := hx
    exact (minDegree_le hx).trans (card_le_card inter_subset_right)
  · simp [minDegree, hx]

theorem le_minDegree_iff {n : ℕ} {N : Fin n → Finset (Fin n)}
    {X Y : Finset (Fin n)} {a : ℕ} (ha : a ≤ Y.card) :
    a ≤ minDegree N X Y ↔ ∀ x ∈ X, a ≤ (N x ∩ Y).card := by
  by_cases hX : X.Nonempty
  · simp only [minDegree, dif_pos hX, le_inf'_iff]
  · simp [minDegree, not_nonempty_iff_eq_empty.mp hX, ha]

theorem minDegree_mono {n : ℕ} (N : Fin n → Finset (Fin n))
    {X X' Y : Finset (Fin n)} (hX : X' ⊆ X) :
    minDegree N X Y ≤ minDegree N X' Y :=
  (le_minDegree_iff (minDegree_le_card N X Y)).2 fun _ hx => minDegree_le (hX hx)

theorem exists_minDegree {n : ℕ} (N : Fin n → Finset (Fin n)) {X Y : Finset (Fin n)}
    (hX : X.Nonempty) : ∃ x ∈ X, minDegree N X Y = (N x ∩ Y).card := by
  simpa only [minDegree, dif_pos hX] using
    (Finset.exists_mem_eq_inf' hX (fun x => (N x ∩ Y).card))

noncomputable def density {n : ℕ} (N : Fin n → Finset (Fin n))
    (X Y : Finset (Fin n)) : ℝ :=
  (minDegree N X Y : ℝ) / (Y.card : ℝ)

theorem density_le_one {n : ℕ} (N : Fin n → Finset (Fin n)) (X Y : Finset (Fin n)) :
    density N X Y ≤ 1 := by
  by_cases hY : Y.Nonempty
  · have h : (0 : ℝ) < Y.card := by exact_mod_cast card_pos.mpr hY
    exact (div_le_iff₀ h).2 (by simpa using (show (minDegree N X Y : ℝ) ≤ Y.card by
      exact_mod_cast minDegree_le_card N X Y))
  · simp [density, not_nonempty_iff_eq_empty.mp hY]

theorem density_mono {n : ℕ} (N : Fin n → Finset (Fin n))
    {X X' Y : Finset (Fin n)} (hX : X' ⊆ X) : density N X Y ≤ density N X' Y := by
  unfold density
  exact div_le_div_of_nonneg_right (by exact_mod_cast minDegree_mono N hX) (Nat.cast_nonneg _)

theorem le_density {n : ℕ} (N : Fin n → Finset (Fin n))
    {X Y : Finset (Fin n)} {q : ℝ} (hY : Y.Nonempty)
    (h : ∀ x ∈ X, q ≤ ((N x ∩ Y).card : ℝ) / Y.card)
    (hX : X.Nonempty ∨ q ≤ 1) : q ≤ density N X Y := by
  by_cases hx : X.Nonempty
  · obtain ⟨x, hx, hmin⟩ := exists_minDegree N hx
    unfold density
    rw [hmin]
    exact h x hx
  · have hpos : Y.card ≠ 0 := (card_pos.mpr hY).ne'
    simpa [density, minDegree, hx, hpos] using hX.resolve_left hx

def State.weight {n r : ℕ} (S : State n r) : ℕ :=
  S.reservoir.card + ∑ i, (S.pages i).card

theorem weight_lt {n r : ℕ} {S S' : State n r}
    (hX : S'.reservoir ⊆ S.reservoir) (hY : ∀ i, S'.pages i ⊆ S.pages i)
    (h : S'.reservoir ≠ S.reservoir ∨ ∃ i, S'.pages i ≠ S.pages i) :
    S'.weight < S.weight := by
  unfold State.weight
  have hx := card_le_card hX
  have hy i := card_le_card (hY i)
  rcases h with h | ⟨i, hi⟩
  · have hlt : S'.reservoir.card < S.reservoir.card :=
      lt_of_le_of_ne hx (fun e => h (eq_of_subset_of_card_le hX e.ge))
    exact Nat.add_lt_add_of_lt_of_le hlt (sum_le_sum fun j _ => hy j)
  · have hlt : (S'.pages i).card < (S.pages i).card :=
      lt_of_le_of_ne (hy i) (fun e => hi (eq_of_subset_of_card_le (hY i) e.ge))
    exact Nat.add_lt_add_of_le_of_lt hx
      (sum_lt_sum (fun j _ => hy j) ⟨i, mem_univ _, hlt⟩)

noncomputable def retained {r : ℕ} (bump : ℝ) : ℝ :=
  (1 / (3 : ℝ) ^ (4 * r)) *
    Real.exp (-(4 * (r : ℝ) * Real.sqrt r) * Real.sqrt (bump + 1))

theorem retained_pos {r : ℕ} (bump : ℝ) : 0 < retained (r := r) bump := by
  unfold retained
  positivity

theorem retained_le_one {r : ℕ} (bump : ℝ) : retained (r := r) bump ≤ 1 := by
  unfold retained
  have he : Real.exp (-(4 * (r : ℝ) * Real.sqrt r) * Real.sqrt (bump + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.sqrt_nonneg _))
  have hpow : (1 : ℝ) ≤ 3 ^ (4 * r) := one_le_pow₀ (by norm_num)
  have h : 1 / (3 : ℝ) ^ (4 * r) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using hpow)
  calc
    _ ≤ 1 * 1 := mul_le_mul h he (Real.exp_pos _).le zero_le_one
    _ = _ := one_mul _

theorem retained_antitone {r : ℕ} {bump μ : ℝ} (h : bump ≤ μ) :
    retained (r := r) μ ≤ retained (r := r) bump := by
  unfold retained
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (by linarith)) (neg_nonpos.mpr (by positivity))

/-- Observable invariants for one nonterminal stage of the paper's book algorithm. -/
structure Step {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (cutoff : ℝ)
    (α : Fin r → ℝ) (S S' : State n r) (i : Fin r) (bump : ℝ) (colour : Bool) : Prop where
  frame : Frame χ S'.spine S'.reservoir S'.pages
  reservoir_sub : S'.reservoir ⊆ S.reservoir
  pages_sub : ∀ j, S'.pages j ⊆ S.pages j
  weight_lt : S'.weight < S.weight
  pages_other : ∀ j ≠ i, S'.pages j = S.pages j
  pages_count : (S'.pages i).card = minDegree (neighbours χ hr i) S.reservoir (S.pages i)
  density_other : ∀ j ≠ i, density (neighbours χ hr j) S.reservoir (S.pages j)
    ≤ density (neighbours χ hr j) S'.reservoir (S'.pages j)
  colour_case : colour = true →
    (∀ j ≠ i, S'.spine j = S.spine j) ∧
    (S'.spine i).card = (S.spine i).card + 1 ∧
    retained (r := r) cutoff / (r : ℝ) * (S.reservoir.card : ℝ) - 1 ≤ (S'.reservoir.card : ℝ) ∧
    density (neighbours χ hr i) S.reservoir (S.pages i) - α i
      ≤ density (neighbours χ hr i) S'.reservoir (S'.pages i)
  boost_case : colour = false →
    cutoff < bump ∧ S'.spine = S.spine ∧
    retained (r := r) bump * (S.reservoir.card : ℝ) ≤ (S'.reservoir.card : ℝ) ∧
    density (neighbours χ hr i) S.reservoir (S.pages i) + bump * α i
      ≤ density (neighbours χ hr i) S'.reservoir (S'.pages i)

theorem step_from_density_choice {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (cutoff : ℝ)
    (hcutoff : 0 ≤ cutoff) (α : Fin r → ℝ) (hα : ∀ i, 0 < α i) (S : State n r)
    (F : Frame χ S.spine S.reservoir S.pages)
    (hX : S.reservoir.Nonempty)
    (hd : ∀ i, 0 < minDegree (neighbours χ hr i) S.reservoir (S.pages i))
    (x : Fin n) (hx : x ∈ S.reservoir) (j : Fin r) (bump : ℝ)
    (V : Finset (Fin n)) (hV : V ⊆ S.reservoir)
    (hsz : retained (r := r) bump * (S.reservoir.card : ℝ) ≤ (V.card : ℝ))
    (W : Fin r → Finset (Fin n))
    (hW : ∀ i, W i ⊆ neighbours χ hr i x ∩ S.pages i)
    (hWc : ∀ i, (W i).card = minDegree (neighbours χ hr i) S.reservoir (S.pages i))
    (hl : ∀ y ∈ V, density (neighbours χ hr j) S.reservoir (S.pages j) + bump * α j ≤
      (((neighbours χ hr j y ∩ W j).card : ℝ) / (W j).card))
    (ha : ∀ y ∈ V, ∀ i, density (neighbours χ hr i) S.reservoir (S.pages i) - α i ≤
      (((neighbours χ hr i y ∩ W i).card : ℝ) / (W i).card)) :
    ∃ (S' : State n r) (i : Fin r) (colour : Bool), Step χ hr cutoff α S S' i bump colour := by
  classical
  have hVne : V.Nonempty := by
    have hs : 0 < retained (r := r) bump * (S.reservoir.card : ℝ) :=
      mul_pos (retained_pos _) (by exact_mod_cast card_pos.mpr hX)
    exact card_pos.mp (by exact_mod_cast hs.trans_le hsz)
  have hWne (i : Fin r) : (W i).Nonempty := card_pos.mp (hWc i ▸ hd i)
  have hy (i : Fin r) : W i ⊆ S.pages i := (hW i).trans inter_subset_right
  by_cases hbump : bump ≤ cutoff
  · obtain ⟨i, hi⟩ := exists_large_colour χ hr V x
    let V' := V ∩ neighbours χ hr i x
    let Y' := Function.update S.pages i (W i)
    let T' := Function.update S.spine i (insert x (S.spine i))
    let S' : State n r := ⟨T', V', Y'⟩
    have hsub : V' ⊆ S.reservoir := inter_subset_left.trans hV
    have hsubY (k : Fin r) : Y' k ⊆ S.pages k := by
      by_cases e : k = i
      · subst k; simpa [Y'] using hy i
      · simp [Y', Function.update_of_ne e]
    obtain ⟨newFrame, hlt, hcard⟩ := F.colour_step hr x hx i hV
      (by simpa only [inter_comm] using hW i)
    have hrob : S'.weight < S.weight := weight_lt hsub hsubY (Or.inl fun e => by
      change V' = S.reservoir at e
      exact (ne_of_lt hlt) (congrArg Finset.card e))
    have hmain := le_density (neighbours χ hr i) (X := V') (hWne i)
      (fun _ hy' => ha _ (mem_inter.mp hy').1 i)
      (Or.inr (by linarith [density_le_one (neighbours χ hr i) S.reservoir (S.pages i), hα i]))
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hscale : retained (r := r) cutoff * (S.reservoir.card : ℝ) ≤ (V.card : ℝ) :=
      (mul_le_mul_of_nonneg_right (retained_antitone hbump) (Nat.cast_nonneg _)).trans hsz
    have hrsize : retained (r := r) cutoff / (r : ℝ) * (S.reservoir.card : ℝ) - 1 ≤ (V'.card : ℝ) := by
      apply le_trans _ hi
      apply (le_div_iff₀ hr').2
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have he : retained (r := r) cutoff / (r : ℝ) * (S.reservoir.card : ℝ) * (r : ℝ) =
          retained (r := r) cutoff * (S.reservoir.card : ℝ) := by field_simp
      rw [sub_mul, he, one_mul]
      linarith
    refine ⟨S', i, true, newFrame, hsub, hsubY, hrob, ?_, ?_, ?_, ?_, by simp⟩
    · intro k hk
      simp [S', Y', Function.update_of_ne hk]
    · simpa [S', Y'] using hWc i
    · intro k hk
      simpa [S', Y', Function.update_of_ne hk] using density_mono (neighbours χ hr k) hsub
    · intro _
      refine ⟨?_, ?_, hrsize, ?_⟩
      · intro k hk
        simp [S', T', Function.update_of_ne hk]
      · simpa [S', T'] using hcard
      · simpa [S', Y'] using hmain
  · have hbump' : cutoff < bump := lt_of_not_ge hbump
    let Y' := Function.update S.pages j (W j)
    let S' : State n r := ⟨S.spine, V, Y'⟩
    have hsubY (k : Fin r) : Y' k ⊆ S.pages k := by
      by_cases e : k = j
      · subst k; simpa [Y'] using hy j
      · simp [Y', Function.update_of_ne e]
    have hmain := le_density (neighbours χ hr j) (hWne j) hl (Or.inl hVne)
    have hshrink : V ≠ S.reservoir ∨ ∃ i, Y' i ≠ S.pages i := by
      by_contra! hall
      have hpage : W j = S.pages j := by simpa [Y'] using hall.2 j
      rw [hall.1, hpage] at hmain
      have hpos := mul_pos (hcutoff.trans_lt hbump') (hα j)
      linarith
    refine ⟨S', j, false, F.restrict hV hsubY, hV, hsubY, weight_lt hV hsubY hshrink,
      ?_, ?_, ?_, by simp, ?_⟩
    · intro k hk
      simp [S', Y', Function.update_of_ne hk]
    · simpa [S', Y'] using hWc j
    · intro k hk
      simpa [S', Y', Function.update_of_ne hk] using density_mono (neighbours χ hr k) hV
    · intro _
      exact ⟨hbump', rfl, hsz, by simpa [S', Y'] using hmain⟩

end MulticolourRamsey.BookFrame

end

section -- RamseyBookFrameFactors


namespace MulticolourRamsey.BookFactors

open scoped BigOperators

/-- The loss factor decreases the surplus by no more than 3/4 over t colour steps. -/
theorem one_quarter_le_loss_pow (t : ℕ) (ht : 2 ≤ t) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (t : ℝ)) ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    let a : ℝ := t
    let b : ℝ := 1 - 1 / a
    let c : ℝ := 1 - 1 / (a + 1)
    let u : ℝ := 1 / ((a + 1) * (a - 1))
    have ha2 : 2 ≤ a := by dsimp [a]; exact_mod_cast ht
    have ha : 0 < a := by linarith
    have hap : 0 < a + 1 := by linarith
    have ham : 0 < a - 1 := by linarith
    have hd : 0 < (a + 1) * (a - 1) := mul_pos hap ham
    have hu : 0 < u := one_div_pos.mpr hd
    have hb : 0 ≤ b := by dsimp [b]; rw [sub_nonneg]; exact (div_le_iff₀ ha).2 (by linarith)
    have hc : 0 ≤ c := by dsimp [c]; rw [sub_nonneg]; exact (div_le_iff₀ hap).2 (by linarith)
    have heq : b * (1 + u) = c := by
      dsimp [b, u, c]
      field_simp
      ring
    have hmore : 1 / a ≤ a * u := by
      dsimp [u]
      rw [mul_one_div, le_div_iff₀ hd, div_mul_eq_mul_div, div_le_iff₀ ha]
      nlinarith
    have hcanc : c * (1 + 1 / a) = 1 := by
      dsimp [c]
      field_simp
      ring
    have H : b ^ t ≤ c ^ (t + 1) := by
      rw [pow_succ, ← heq, mul_pow]
      rw [heq]
      calc
        b ^ t = b ^ t * (c * (1 + 1 / a)) := by rw [hcanc, mul_one]
        _ ≤ b ^ t * (c * (1 + a * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith : 1 + 1 / a ≤ 1 + a * u) hc)
            (pow_nonneg hb _)
        _ ≤ b ^ t * (c * (1 + u) ^ t) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
          exact mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ u) t) hc
        _ = _ := by ring
    change (1 / 4 : ℝ) ≤ (1 - 1 / ((t + 1 : ℕ) : ℝ)) ^ (t + 1)
    rw [Nat.cast_add, Nat.cast_one]
    exact ih.trans H

theorem loss_bounds {t : ℕ} (ht : 2 ≤ t) :
    0 ≤ (1 - 1 / (t : ℝ)) ∧ (1 - 1 / (t : ℝ)) ≤ 1 := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0 : ℝ) < t := by linarith
  constructor
  · rw [sub_nonneg]
    exact (div_le_iff₀ hp).2 (by linarith)
  · linarith [one_div_nonneg.mpr hp.le]

theorem boost_prod_ge_one {t : ℕ} (ht : 2 ≤ t) (B : List ℝ)
    (hB : ∀ bump ∈ B, 0 ≤ bump) :
    1 ≤ (B.map (fun bump => 1 + bump / (t : ℝ))).prod := by
  have ht' : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  induction B with
  | nil => simp
  | cons bump B ih =>
    rw [List.map_cons, List.prod_cons]
    have hu : 1 ≤ 1 + bump / (t : ℝ) := by
      have hl := hB bump (by simp)
      linarith [div_nonneg hl ht']
    exact one_le_mul_of_one_le_of_one_le hu (ih (fun b hb => hB b (by simp [hb])))

theorem surplus_and_boost_bound {t a : ℕ} (ht : 2 ≤ t) (ha : a ≤ t)
    {p₀ p δ : ℝ} (hδ : 0 < δ) (hp₀ : 0 ≤ p₀) (hp : p ≤ 1)
    (B : List ℝ) (hB : ∀ bump ∈ B, 0 ≤ bump)
    (hs : δ * (1 - 1 / (t : ℝ)) ^ a *
        (B.map (fun bump => 1 + bump / (t : ℝ))).prod ≤ p - p₀ + δ) :
    p₀ - 3 * δ / 4 ≤ p ∧
      δ / (4 * (t : ℝ)) ≤ (p - p₀ + δ) / (t : ℝ) ∧
      δ / 4 * (B.map (fun bump => 1 + bump / (t : ℝ))).prod ≤ 1 + δ := by
  let P := (B.map (fun bump => 1 + bump / (t : ℝ))).prod
  have hP : 1 ≤ P := boost_prod_ge_one ht B hB
  obtain ⟨hn, hu⟩ := loss_bounds ht
  have hpow : (1 / 4 : ℝ) ≤ (1 - 1 / (t : ℝ)) ^ a :=
    (one_quarter_le_loss_pow t ht).trans (pow_le_pow_of_le_one hn hu ha)
  have hs' : δ / 4 * P ≤ p - p₀ + δ := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hδ.le) (by linarith : 0 ≤ P)
    calc
      δ / 4 * P = δ * (1 / 4) * P := by ring
      _ ≤ _ := h.trans hs
  have hs₀ : δ / 4 ≤ p - p₀ + δ := by
    have h := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ δ / 4)
    simpa only [mul_one] using h.trans hs'
  refine ⟨by linarith, ?_, hs'.trans (by linarith)⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right hs₀ (Nat.cast_nonneg _)

end MulticolourRamsey.BookFactors

end

section -- RamseyBookFrameAccounting


namespace MulticolourRamsey.BookFrame

open Finset BookFactors
open scoped BigOperators

def coloursUsed {n r : ℕ} (S : State n r) : ℕ := ∑ i, (S.spine i).card

noncomputable def reservoirFactor {r : ℕ} (B : Fin r → List ℝ) : ℝ :=
  ∏ i, ((B i).map (retained (r := r))).prod

theorem reservoirFactor_cons {r : ℕ} (B : Fin r → List ℝ) (i : Fin r) (bump : ℝ) :
    reservoirFactor (Function.update B i (bump :: B i)) =
      retained (r := r) bump * reservoirFactor B := by
  classical
  let f (j : Fin r) := ((B j).map (retained (r := r))).prod
  let g (j : Fin r) :=
    ((Function.update B i (bump :: B i) j).map (retained (r := r))).prod
  have he : ∏ j ∈ univ.erase i, g j = ∏ j ∈ univ.erase i, f j := by
    apply prod_congr rfl
    intro j hj
    simp [f, g, Function.update_of_ne (ne_of_mem_erase hj)]
  have hgi : g i = retained (r := r) bump * f i := by simp [g, f]
  change (∏ j, g j) = retained (r := r) bump * (∏ j, f j)
  rw [← prod_erase_mul univ g (mem_univ i), ← prod_erase_mul univ f (mem_univ i), he, hgi]
  ring

theorem reservoir_retention {x mass s : ℝ} {c e : ℕ}
    (h : mass - (c : ℝ) ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * mass - ((c + e : ℕ) : ℝ) ≤ s * x - (e : ℝ) := by
  have H := mul_le_mul_of_nonneg_left h hs
  have H' := mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast
  linarith only [H, H']

theorem density_mul_card {n : ℕ} (N : Fin n → Finset (Fin n)) (X Y : Finset (Fin n)) :
    density N X Y * (Y.card : ℝ) = minDegree N X Y := by
  by_cases hY : Y.card = 0
  · have hd := minDegree_le_card N X Y
    rw [hY] at hd
    rw [Nat.eq_zero_of_le_zero hd, hY, Nat.cast_zero, mul_zero]
  · unfold density
    exact div_mul_cancel₀ _ (by exact_mod_cast hY)

noncomputable def tolerance {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (t : ℕ) (p₀ δ : ℝ) (S : State n r) (i : Fin r) : ℝ :=
  (density (neighbours χ hr i) S.reservoir (S.pages i) - p₀ + δ) / (t : ℝ)

structure Accounts {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (t : ℕ) (p₀ δ cutoff : ℝ) (S₀ S : State n r) (B : Fin r → List ℝ) : Prop where
  threshold : ∀ i, ∀ bump ∈ B i, cutoff < bump
  surplus : ∀ i, δ * (1 - 1 / (t : ℝ)) ^ (S.spine i).card *
    ((B i).map (fun b => 1 + b / (t : ℝ))).prod ≤
      density (neighbours χ hr i) S.reservoir (S.pages i) - p₀ + δ
  pages : ∀ i, (p₀ - 3 * δ / 4) ^ ((S.spine i).card + (B i).length) *
    ((S₀.pages i).card : ℝ) ≤ ((S.pages i).card : ℝ)
  reservoir : (retained (r := r) cutoff / (r : ℝ)) ^ coloursUsed S *
    reservoirFactor B * (S₀.reservoir.card : ℝ) - (coloursUsed S : ℝ) ≤
      (S.reservoir.card : ℝ)

theorem Accounts.initial {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (t : ℕ) (p₀ δ cutoff : ℝ) (X : Finset (Fin n)) (Y : Fin r → Finset (Fin n))
    (h : ∀ i, p₀ ≤ density (neighbours χ hr i) X (Y i)) :
    let S : State n r := ⟨fun _ => ∅, X, Y⟩
    Accounts χ hr t p₀ δ cutoff S S (fun _ => []) := by
  dsimp
  refine ⟨by simp, ?_, by simp, ?_⟩
  · intro i
    simp only [card_empty, pow_zero, mul_one, List.map_nil, List.prod_nil]
    linarith [h i]
  · simp [coloursUsed, reservoirFactor]

theorem Accounts.bounds {n r : ℕ} {χ : Coloring n r} {hr : 0 < r}
    {t : ℕ} {p₀ δ cutoff : ℝ} {S₀ S : State n r} {B : Fin r → List ℝ}
    (A : Accounts χ hr t p₀ δ cutoff S₀ S B) (ht : 2 ≤ t) (hp₀ : 0 ≤ p₀)
    (hδ : 0 < δ) (hc : 0 ≤ cutoff) (hcap : ∀ i, (S.spine i).card ≤ t) (i : Fin r) :
    p₀ - 3 * δ / 4 ≤ density (neighbours χ hr i) S.reservoir (S.pages i) ∧
      δ / (4 * (t : ℝ)) ≤ tolerance χ hr t p₀ δ S i ∧
      δ / 4 * ((B i).map (fun bump => 1 + bump / (t : ℝ))).prod ≤ 1 + δ := by
  exact surplus_and_boost_bound ht (hcap i) hδ hp₀ (density_le_one _ _ _) (B i)
    (fun _ h => hc.trans (A.threshold i _ h).le) (A.surplus i)

theorem coloursUsed_increase {n r : ℕ} {S S' : State n r} {i : Fin r}
    (hC : ∀ j ≠ i, S'.spine j = S.spine j)
    (hI : (S'.spine i).card = (S.spine i).card + 1) :
    coloursUsed S' = coloursUsed S + 1 := by
  unfold coloursUsed
  let f (j : Fin r) := (S.spine j).card
  let g (j : Fin r) := (S'.spine j).card
  have h : ∑ j ∈ univ.erase i, g j = ∑ j ∈ univ.erase i, f j := by
    apply sum_congr rfl
    intro j hj
    simp [f, g, hC j (ne_of_mem_erase hj)]
  change ∑ j, g j = (∑ j, f j) + 1
  rw [← sum_erase_add univ g (mem_univ i), ← sum_erase_add univ f (mem_univ i), h]
  change _ + (S'.spine i).card = _ + (S.spine i).card + 1
  rw [hI, Nat.add_assoc]

end MulticolourRamsey.BookFrame

end

section -- RamseyBookFrameAdvance


namespace MulticolourRamsey.BookFrame

open Finset BookFactors
open scoped BigOperators

theorem Accounts.advance {n r : ℕ} {χ : Coloring n r} {hr : 0 < r}
    {t : ℕ} {p₀ δ cutoff : ℝ} {S₀ S S' : State n r} {B : Fin r → List ℝ}
    {i : Fin r} {bump : ℝ} {colour : Bool}
    (A : Accounts χ hr t p₀ δ cutoff S₀ S B)
    (K : Step χ hr cutoff (tolerance χ hr t p₀ δ S) S S' i bump colour)
    (ht : 2 ≤ t) (hp₀ : 0 ≤ p₀) (hδ : 0 < δ) (hc : 0 ≤ cutoff)
    (hfloor : 0 ≤ p₀ - 3 * δ / 4) (hcap : ∀ j, (S.spine j).card ≤ t) :
    Accounts χ hr t p₀ δ cutoff S₀ S'
      (if colour then B else Function.update B i (bump :: B i)) := by
  classical
  let p (T : State n r) (j : Fin r) := density (neighbours χ hr j) T.reservoir (T.pages j)
  let q (T : State n r) (j : Fin r) := p T j - p₀ + δ
  let base : ℝ := 1 - 1 / (t : ℝ)
  let low : ℝ := p₀ - 3 * δ / 4
  let ε : ℝ := retained (r := r) cutoff / (r : ℝ)
  let g (L : List ℝ) := (L.map (fun b => 1 + b / (t : ℝ))).prod
  have hε : 0 ≤ ε := div_nonneg (retained_pos _).le (Nat.cast_nonneg _)
  have hε' : ε ≤ 1 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    dsimp [ε]
    rw [div_le_iff₀ hr', one_mul]
    exact (retained_le_one _).trans hr1
  have hdensity : low ≤ p S i := (A.bounds ht hp₀ hδ hc hcap i).1
  have hpage : (p S i) * ((S.pages i).card : ℝ) = ((S'.pages i).card : ℝ) := by
    rw [K.pages_count]
    exact density_mul_card _ _ _
  have hpages :
      low ^ ((S.spine i).card + (B i).length + 1) * ((S₀.pages i).card : ℝ) ≤
        ((S'.pages i).card : ℝ) := by
    rw [← hpage, pow_succ]
    calc
      _ = low * (low ^ ((S.spine i).card + (B i).length) * ((S₀.pages i).card : ℝ)) := by ring
      _ ≤ low * ((S.pages i).card : ℝ) := mul_le_mul_of_nonneg_left (A.pages i) hfloor
      _ ≤ _ := mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg _)
  cases colour
  · have ⟨hb, hsp, hret, hboost⟩ := K.boost_case rfl
    simp only [Bool.false_eq_true, if_false]
    change p S i + bump * (q S i / (t : ℝ)) ≤ p S' i at hboost
    have hsp' (j : Fin r) : S'.spine j = S.spine j := congrFun hsp j
    have hq : (1 + bump / (t : ℝ)) * q S i ≤ q S' i := by
      rw [show (1 + bump / (t : ℝ)) * q S i =
        q S i + bump * (q S i / (t : ℝ)) by ring]
      dsimp only [q] at hboost ⊢
      linarith only [hboost]
    have hqco : 0 ≤ 1 + bump / (t : ℝ) := by
      have hbn := (hc.trans hb.le)
      positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j b h
      by_cases e : j = i
      · subst j
        simp only [Function.update_self, List.mem_cons] at h
        exact h.elim (fun eq => eq ▸ hb) (A.threshold i b)
      · exact A.threshold j b (by simpa [Function.update_of_ne e] using h)
    · intro j
      by_cases e : j = i
      · subst j
        simp only [Function.update_self, List.map_cons, List.prod_cons, hsp' i]
        change δ * base ^ (S.spine i).card * ((1 + bump / (t : ℝ)) * g (B i)) ≤ q S' i
        rw [show δ * base ^ (S.spine i).card * ((1 + bump / (t : ℝ)) * g (B i)) =
          (1 + bump / (t : ℝ)) * (δ * base ^ (S.spine i).card * g (B i)) by ring]
        exact (mul_le_mul_of_nonneg_left (A.surplus i) hqco).trans hq
      · rw [Function.update_of_ne e, hsp' j]
        exact (A.surplus j).trans (by linarith only [K.density_other j e])
    · intro j
      by_cases e : j = i
      · subst j
        simp only [Function.update_self, List.length_cons, hsp' i]
        simpa only [Nat.add_assoc] using hpages
      · rw [Function.update_of_ne e, hsp' j, K.pages_other j e]
        exact A.pages j
    · have hC : coloursUsed S' = coloursUsed S := by simp [coloursUsed, hsp]
      rw [hC, reservoirFactor_cons]
      have hkeep := reservoir_retention (e := 0) A.reservoir (retained_pos (r := r) bump).le (retained_le_one (r := r) bump)
      simp only [Nat.add_zero, Nat.cast_zero, sub_zero] at hkeep
      exact (le_of_eq (by (try dsimp only [ε]); push_cast; ring)).trans (hkeep.trans hret)
  · obtain ⟨hC, hI, hret, hloss⟩ := K.colour_case rfl
    simp only [↓reduceIte]
    change p S i - q S i / (t : ℝ) ≤ p S' i at hloss
    have hq : base * q S i ≤ q S' i := by
      rw [show base * q S i = q S i - q S i / (t : ℝ) by dsimp [base]; ring]
      dsimp only [q] at hloss ⊢
      linarith only [hloss]
    refine ⟨A.threshold, ?_, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · subst j
        rw [hI, pow_succ]
        change δ * (base ^ (S.spine i).card * base) * g (B i) ≤ q S' i
        rw [show δ * (base ^ (S.spine i).card * base) * g (B i) =
          base * (δ * base ^ (S.spine i).card * g (B i)) by ring]
        exact (mul_le_mul_of_nonneg_left (A.surplus i) (loss_bounds ht).1).trans hq
      · rw [hC j e]
        exact (A.surplus j).trans (by linarith only [K.density_other j e])
    · intro j
      by_cases e : j = i
      · subst j
        rw [hI, show (S.spine i).card + 1 + (B i).length =
          (S.spine i).card + (B i).length + 1 by omega]
        exact hpages
      · rw [hC j e, K.pages_other j e]
        exact A.pages j
    · rw [coloursUsed_increase hC hI, pow_succ]
      have hkeep := reservoir_retention (e := 1) A.reservoir hε hε'
      push_cast at hkeep
      exact (le_of_eq (by (try dsimp only [ε]); push_cast; ring)).trans (hkeep.trans hret)

end MulticolourRamsey.BookFrame

end

section -- RamseyGeometryStandalone



/-! Finite weighted form of Lemma 3.2, Balister et al., arXiv:2410.17197v2. -/

open scoped BigOperators

namespace RamseyGeometry

/-- A finite Euclidean Gram kernel, with dimension allowed to vary by colour. -/
def gram {ι X : Type*} {D : ι → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (i : ι) (x y : X) : ℝ :=
  ∑ k, v x i k * v y i k

theorem weighted_gram_product_nonneg {ι X : Type*} [Fintype ι] [Fintype X]
    {D : ι → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ) :
    0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, gram v i x y) := by
  classical
  let a (x : X) (k : ∀ i, D i) : ℝ := w x * (∏ i, v x i (k i))
  have h (x y : X) :
      w x * w y * (∏ i, gram v i x y) = ∑ k : ∀ i, D i, a x k * a y k := by
    simp only [gram, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, a]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  -- Move the coordinate assignment to the outside, then factor the two independent sums.
  calc
    (∑ y, ∑ x, ∑ k : ∀ i, D i, a x k * a y k) =
        ∑ k : ∀ i, D i, ∑ y, ∑ x, a x k * a y k := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X))
        (t := (Finset.univ : Finset (∀ i, D i)))]
    _ = ∑ k : ∀ i, D i, (∑ x, a x k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, mul_comm]
    _ ≥ 0 := Finset.sum_nonneg fun k _ => sq_nonneg _

/-- The product of arbitrary nonnegative integral powers of the paired inner products. -/
theorem weighted_mixed_moment_nonneg {ι X : Type*} [Fintype ι] [Fintype X]
    {D : ι → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ) (m : ι → ℕ) :
    0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, (gram v i x y) ^ m i) := by
  classical
  let v' (x : X) (j : Sigma (fun i => Fin (m i))) (k : D j.1) : ℝ :=
    v x j.1 k
  have hv (x y : X) :
      (∏ j : Sigma (fun i => Fin (m i)), gram v' j x y) =
        ∏ i, (gram v i x y) ^ m i := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i hi
    change (∏ _ : Fin (m i), gram v i x y) = (gram v i x y) ^ m i
    simp
  simpa only [hv] using weighted_gram_product_nonneg v' w

end RamseyGeometry


/-! The scalar kernel in equation (5) and both bounds of Lemma 3.3,
Balister et al., arXiv:2410.17197v2. -/

open scoped BigOperators

namespace RamseyGeometry

/-- The real value of the entire function denoted by `2 + cosh √x` in the paper. -/
noncomputable def kernel (x : ℝ) : ℝ :=
  2 + if 0 ≤ x then Real.cosh (Real.sqrt x) else Real.cos (Real.sqrt (-x))

theorem hasSum_kernel (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / ((2 * n).factorial : ℝ) + if n = 0 then 2 else 0)
      (kernel x) := by
  have hp : HasSum (fun n : ℕ => x ^ n / ((2 * n).factorial : ℝ))
      (if 0 ≤ x then Real.cosh (Real.sqrt x) else Real.cos (Real.sqrt (-x))) := by
    split_ifs with hx
    · convert Real.hasSum_cosh (Real.sqrt x) using 1
      funext n
      rw [pow_mul, Real.sq_sqrt hx]
    · convert Real.hasSum_cos (Real.sqrt (-x)) using 1
      funext n
      rw [pow_mul, Real.sq_sqrt (show 0 ≤ -x by linarith), ← mul_pow]
      simp
  have htwo : HasSum (fun n : ℕ => if n = 0 then (2 : ℝ) else 0) 2 := by
    exact hasSum_ite_eq 0 2
  simpa only [kernel, add_comm] using hp.add htwo

theorem one_le_kernel (x : ℝ) : 1 ≤ kernel x := by
  unfold kernel
  split
  · linarith [Real.one_le_cosh (Real.sqrt x)]
  · linarith [Real.neg_one_le_cos (Real.sqrt (-x))]

theorem kernel_le_three_of_neg {x : ℝ} (hx : x < 0) : kernel x ≤ 3 := by
  simp only [kernel, if_neg (not_le.mpr hx)]
  linarith [Real.cos_le_one (Real.sqrt (-x))]

theorem le_kernel (x : ℝ) : x ≤ kernel x := by
  by_cases hx : 0 ≤ x
  · have hseries := Real.hasSum_cosh (Real.sqrt x)
    have hpartial := hseries.summable.sum_le_tsum (Finset.range 3)
      (fun k _ => by positivity)
    rw [hseries.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ] at hpartial
    norm_num [Real.sq_sqrt hx] at hpartial
    have h₄ : Real.sqrt x ^ 4 = x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hx]
    rw [h₄] at hpartial
    simp only [kernel, if_pos hx]
    nlinarith [sq_nonneg (x - 6)]
  · linarith [one_le_kernel x]

theorem kernel_le_three_mul_exp {x u : ℝ} (hxu : x ≤ u) :
    kernel x ≤ 3 * Real.exp (Real.sqrt u) := by
  have he : 1 ≤ Real.exp (Real.sqrt u) := Real.one_le_exp (Real.sqrt_nonneg _)
  by_cases hx : 0 ≤ x
  · simp only [kernel, if_pos hx, Real.cosh_eq]
    have h₁ := Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hxu)
    have h₂ : Real.exp (-Real.sqrt x) ≤ Real.exp (Real.sqrt u) :=
      Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg u])
    linarith
  · have h₁ := kernel_le_three_of_neg (lt_of_not_ge hx)
    linarith

/-- Equation (5), with the excluded index expressed by `Finset.erase`. -/
noncomputable def testFunction {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  ∑ j, x j * (∏ i ∈ Finset.univ.erase j, kernel (x i))

theorem testFunction_factor {r : ℕ} (x : Fin r → ℝ) :
    testFunction x = (∏ i, kernel (x i)) * (∑ j, x j / kernel (x j)) := by
  classical
  rw [testFunction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.prod_erase_mul _ _ hj]
  field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_kernel (x j)))]

theorem testFunction_le_inside {r : ℕ} (x : Fin r → ℝ)
    (_hx : ∀ i, -(3 * (r : ℝ)) ≤ x i) :
    testFunction x ≤ (3 : ℝ) ^ r * (r : ℝ) *
      Real.exp (∑ i, Real.sqrt (x i + 3 * (r : ℝ))) := by
  have hk : ∀ i : Fin r, 0 ≤ kernel (x i) :=
    fun i => le_trans zero_le_one (one_le_kernel _)
  have hsum : ∑ i, x i / kernel (x i) ≤ (r : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_kernel _))).mpr
          (by simpa using le_kernel (x i))
      _ = _ := by simp
  have hp : (∏ i, kernel (x i)) ≤
      (3 : ℝ) ^ r * Real.exp (∑ i, Real.sqrt (x i + 3 * (r : ℝ))) := by
    have hthree : (∏ _ : Fin r, (3 : ℝ)) = (3 : ℝ) ^ r := by simp
    rw [Real.exp_sum, ← hthree, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => hk i) fun i _ =>
      kernel_le_three_mul_exp (by linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [testFunction_factor]
  calc
    _ ≤ (∏ i, kernel (x i)) * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (Finset.prod_nonneg fun i _ => hk i)
    _ ≤ _ := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (r : ℝ))

theorem testFunction_le_outside {r : ℕ} (x : Fin r → ℝ) (j : Fin r)
    (hj : x j ≤ -(3 * (r : ℝ))) :
    testFunction x ≤ -1 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from j.pos)
  have hk (i : Fin r) : 0 < kernel (x i) :=
    lt_of_lt_of_le zero_lt_one (one_le_kernel _)
  have hrest : ∑ i ∈ Finset.univ.erase j, x i / kernel (x i) ≤ (r : ℝ) - 1 := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase j, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (div_le_iff₀ (hk i)).mpr (by simpa using le_kernel (x i))
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem
          (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (show 1 ≤ r from j.pos), Nat.cast_one]
  have hj' : x j / kernel (x j) ≤ -(r : ℝ) := by
    apply (div_le_iff₀ (hk j)).mpr
    have hh := kernel_le_three_of_neg (show x j < 0 by linarith)
    have ht := mul_le_mul_of_nonneg_left hh hr.le
    linarith
  have hsum : ∑ i, x i / kernel (x i) ≤ -1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    linarith
  have hp : (1 : ℝ) ≤ ∏ i, kernel (x i) := by
    simpa using Finset.prod_le_prod (f := fun _ : Fin r => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun i _ => one_le_kernel (x i))
  rw [testFunction_factor]
  calc
    _ ≤ (∏ i, kernel (x i)) * (-1) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ -1 := by linarith
end RamseyGeometry


/-! A finite-sum proof of the tail estimate in Lemma 3.1 of Balister et al.,
arXiv:2410.17197v2, p. 8. -/

open scoped BigOperators

namespace RamseyGeometry

/-- A bound on an exponential increment, using the upper endpoint to weight it. -/
theorem exponential_increment_budget {a b c C : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hC : c + 1 ≤ C) :
    Real.exp (-C * b) * (Real.exp (c * b) - Real.exp (c * a)) ≤
      c * (Real.exp (-a) - Real.exp (-b)) := by
  have hstep : 0 ≤ Real.exp (c * b) - Real.exp (c * a) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hc))
  have hexp : Real.exp (-C * b) ≤ Real.exp (-(c + 1) * b) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (ha.trans hab)
  have hb₁ : Real.exp (-(c + 1) * b) * Real.exp (c * b) = Real.exp (-b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hb₂ : Real.exp (-(c + 1) * b) * Real.exp (c * a) =
      Real.exp (-b) * Real.exp (-c * (b - a)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hbd : Real.exp (-b) * Real.exp (b - a) = Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsmall : 1 - Real.exp (-c * (b - a)) ≤ c * (b - a) := by
    linarith [Real.add_one_le_exp (-c * (b - a))]
  have hbig : b - a ≤ Real.exp (b - a) - 1 := by
    linarith [Real.add_one_le_exp (b - a)]
  calc
    _ ≤ Real.exp (-(c + 1) * b) * (Real.exp (c * b) - Real.exp (c * a)) :=
      mul_le_mul_of_nonneg_right hexp hstep
    _ = Real.exp (-b) * (1 - Real.exp (-c * (b - a))) := by
      rw [mul_sub, hb₁, hb₂]
      ring
    _ ≤ Real.exp (-b) * (c * (Real.exp (b - a) - 1)) :=
      mul_le_mul_of_nonneg_left
        (hsmall.trans (mul_le_mul_of_nonneg_left hbig hc)) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm (Real.exp (-b)) c, mul_assoc, mul_sub, hbd, mul_one]

/-- The finite layer estimate. The mass above every nonnegative threshold bounds
the full exponential moment with no continuity or integrability hypotheses. -/
theorem finite_exp_tail_upper {Ω : Type*} (s : Finset Ω) (w z : Ω → ℝ)
    {K c C : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hC : c + 1 ≤ C)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (htail : ∀ u : ℝ, 0 ≤ u →
      (∑ i ∈ s.filter (fun i => u ≤ z i), w i) ≤ K * Real.exp (-C * u)) :
    (∑ i ∈ s, w i * Real.exp (c * z i)) ≤ (∑ i ∈ s, w i) + K * c := by
  classical
  have aux (t : Finset Ω) (hst : t ⊆ s) (a : ℝ) (ha : 0 ≤ a)
      (hat : ∀ i ∈ t, a ≤ z i) :
      (∑ i ∈ t, w i * (Real.exp (c * z i) - Real.exp (c * a))) ≤
        K * c * Real.exp (-a) := by
    induction t using Finset.strongInductionOn generalizing a with
    | _ t ih =>
      by_cases hn : t.Nonempty
      · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image t z hn
        have hab : a ≤ z j := hat j hj
        have hb := ha.trans hab
        have hsub : t ⊆ s.filter (fun i => z j ≤ z i) :=
          fun i hi => Finset.mem_filter.mpr ⟨hst hi, hmin i hi⟩
        have hmass : (∑ i ∈ t, w i) ≤ K * Real.exp (-C * z j) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)).trans (htail (z j) hb)
        have hrest := ih (t.erase j) (Finset.erase_ssubset hj)
          (Finset.erase_subset j t |>.trans hst) (z j) hb
          (fun i hi => hmin i (Finset.mem_of_mem_erase hi))
        have herase :
            (∑ i ∈ t, w i * (Real.exp (c * z i) - Real.exp (c * z j))) =
              ∑ i ∈ t.erase j, w i * (Real.exp (c * z i) - Real.exp (c * z j)) := by
          rw [← Finset.sum_erase_add _ _ hj]
          simp
        have hstep : 0 ≤ Real.exp (c * z j) - Real.exp (c * a) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hc))
        have hcost : (∑ i ∈ t, w i) * (Real.exp (c * z j) - Real.exp (c * a)) ≤
            K * (c * (Real.exp (-a) - Real.exp (-z j))) := by
          refine (mul_le_mul_of_nonneg_right hmass hstep).trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (exponential_increment_budget ha hab hc hC) hK
        calc
          _ = (∑ i ∈ t, w i * (Real.exp (c * z i) - Real.exp (c * z j))) +
              (∑ i ∈ t, w i) * (Real.exp (c * z j) - Real.exp (c * a)) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ _ := by rw [herase]; linarith
      · have ht : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        rw [ht, Finset.sum_empty]
        positivity
  have h := aux s (fun _ h => h) 0 le_rfl hz
  simp only [mul_zero, Real.exp_zero, neg_zero, mul_one, mul_sub, Finset.sum_sub_distrib] at h
  linarith

end RamseyGeometry


/-! The finite-law justification of equation (7) in Balister et al.,
arXiv:2410.17197v2. Truncated products of the power series have nonnegative
expectation by Lemma 3.2, and their limit recovers equation (5). -/

open scoped BigOperators Topology
open Filter

namespace RamseyGeometry

theorem weighted_product_polynomial_nonneg {ι X κ : Type*}
    [Fintype ι] [Fintype X] [Fintype κ]
    (g : ι → X → X → ℝ) (w : X → ℝ) (d : κ → ℕ) (b : ι → κ → ℝ)
    (hb : ∀ i k, 0 ≤ b i k)
    (hm : ∀ m : ι → ℕ, 0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, (g i x y) ^ m i)) :
    0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, ∑ k, b i k * (g i x y) ^ d k) := by
  classical
  have hsum : (∑ x, ∑ y, w x * w y * (∏ i, ∑ k, b i k * (g i x y) ^ d k)) =
      ∑ m : ι → κ, (∏ i, b i (m i)) *
        (∑ x, ∑ y, w x * w y * (∏ i, (g i x y) ^ d (m i))) := by
    simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X))
      (t := (Finset.univ : Finset (ι → κ)))]
    simp only [mul_assoc, mul_left_comm]
  rw [hsum]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hb i (m i)) (hm (fun i => d (m i)))

private noncomputable def kernelCoefficient (n : ℕ) : ℝ :=
  (1 / ((2 * n).factorial : ℝ)) + if n = 0 then 2 else 0

private theorem kernelCoefficient_nonneg (n : ℕ) : 0 ≤ kernelCoefficient n := by
  unfold kernelCoefficient
  split <;> positivity

private theorem coefficient_mul_pow (x : ℝ) (n : ℕ) :
    kernelCoefficient n * x ^ n =
      x ^ n / ((2 * n).factorial : ℝ) + if n = 0 then 2 else 0 := by
  by_cases h : n = 0
  · subst n
    norm_num [kernelCoefficient]
  · simp only [kernelCoefficient, if_neg h, add_zero, div_eq_mul_inv, mul_one, mul_comm]

private noncomputable def partialKernel (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 2), kernelCoefficient k * x ^ k

private theorem tendsto_partialKernel (x : ℝ) :
    Tendsto (fun n => partialKernel n x) atTop (𝓝 (kernel x)) := by
  simpa only [Function.comp_def, partialKernel, coefficient_mul_pow] using
    (hasSum_kernel x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)

/-- Equation (7) uses only nonnegative mixed moments of the input kernels. -/
theorem weighted_testFunction_nonneg {r : ℕ} {X : Type*} [Fintype X]
    (g : Fin r → X → X → ℝ) (w : X → ℝ)
    (hm : ∀ m : Fin r → ℕ, 0 ≤ ∑ x, ∑ y, w x * w y * (∏ i, (g i x y) ^ m i)) :
    0 ≤ ∑ x, ∑ y, w x * w y * RamseyGeometry.testFunction (fun i => g i x y) := by
  classical
  let f (j : Fin r) (n : ℕ) (x y : X) : ℝ :=
    g j x y * (∏ i ∈ Finset.univ.erase j, partialKernel n (g i x y))
  have hfin (j : Fin r) (n : ℕ) :
      0 ≤ ∑ x, ∑ y, w x * w y * f j n x y := by
    let b (i : Fin r) (k : ℕ) : ℝ :=
      if i = j then (if k = 1 then 1 else 0) else kernelCoefficient k
    have hb (i : Fin r) (k : Fin (n + 2)) : 0 ≤ b i k.val := by
      unfold b
      split_ifs <;> first | positivity | exact kernelCoefficient_nonneg _
    have hpoly (x y : X) :
        (∏ i, ∑ k : Fin (n + 2), b i k.val * (g i x y) ^ k.val) = f j n x y := by
      dsimp only [f]
      rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin r))
        (fun i => ∑ k : Fin (n + 2), b i k.val * (g i x y) ^ k.val) (Finset.mem_univ j),
        mul_comm]
      congr 1
      · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => b j k * (g j x y) ^ k) (n + 2)]
        simp [b, ite_mul, Finset.mem_range, show 1 < n + 2 by omega]
      · apply Finset.prod_congr rfl
        intro i hi
        have hne := Finset.ne_of_mem_erase hi
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => b i k * (g i x y) ^ k) (n + 2)]
        simp [b, hne, partialKernel]
    simpa only [hpoly] using
      weighted_product_polynomial_nonneg g w Fin.val (fun i k => b i k.val) hb hm
  have hlim (j : Fin r) :
      Tendsto (fun n => ∑ x, ∑ y, w x * w y * f j n x y) atTop
        (𝓝 (∑ x, ∑ y, w x * w y * (g j x y *
          (∏ i ∈ Finset.univ.erase j, kernel (g i x y))))) := by
    apply tendsto_finsetSum
    intro x hx
    apply tendsto_finsetSum
    intro y hy
    apply Tendsto.const_mul
    apply Tendsto.const_mul
    exact tendsto_finsetProd _ (fun i _ => tendsto_partialKernel (g i x y))
  have hlocal (j : Fin r) := ge_of_tendsto' (hlim j) (hfin j)
  unfold testFunction
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X))
    (t := (Finset.univ : Finset (Fin r)))]
  exact Finset.sum_nonneg fun j _ => hlocal j

end RamseyGeometry


/-! Equations (8)–(9) of Balister et al., arXiv:2410.17197v2.
The tail estimate uses finitely many realised values. -/

open scoped BigOperators

namespace RamseyGeometry

noncomputable def beta (r : ℕ) : ℝ := 1 / (3 : ℝ) ^ (4 * r)
noncomputable def cBoost (r : ℕ) : ℝ := 3 * (r : ℝ) * Real.sqrt r
noncomputable def reservoirExponent (r : ℕ) : ℝ := 4 * (r : ℝ) * Real.sqrt r

private theorem constants_budget (r : ℕ) (hr : 0 < r) :
    beta r < 1 / 2 ∧
      (3 : ℝ) ^ r * (r : ℝ) * (beta r + (beta r * (r : ℝ)) * cBoost r) ≤ 1 / 2 := by
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have hr₂ : Real.sqrt (r : ℝ) ≤ r := (Real.sqrt_le_iff).mpr
    ⟨by positivity, by nlinarith⟩
  have hc : cBoost r ≤ 3 * (r : ℝ) ^ 2 := by
    unfold cBoost
    nlinarith [mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ 3 * (r : ℝ) by positivity)]
  have hbeta : 0 < beta r := by unfold beta; positivity
  have hp : (0 : ℝ) < 3 ^ (4 * r) := by positivity
  have hb : (3 : ℝ) ^ 4 ≤ 3 ^ (4 * r) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · unfold beta
    apply (div_lt_iff₀ hp).mpr
    norm_num at hb
    linarith
  · have hmono := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ beta r * (r : ℝ) from mul_nonneg hbeta.le (by positivity))
    have hsum : beta r + (beta r * (r : ℝ)) * cBoost r ≤
        beta r + (beta r * (r : ℝ)) * (3 * (r : ℝ) ^ 2) := by linarith
    refine (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (3 : ℝ) ^ r * (r : ℝ) by positivity)).trans ?_
    unfold beta
    have hpow : (3 : ℝ) ^ (4 * r) = 3 ^ r * 3 ^ (3 * r) := by
      rw [← pow_add]
      congr 1
      omega
    have hquot :
        (3 : ℝ) ^ r * (r : ℝ) *
            (1 / (3 : ℝ) ^ (4 * r) + (1 / (3 : ℝ) ^ (4 * r) * (r : ℝ)) *
              (3 * (r : ℝ) ^ 2)) =
          ((r : ℝ) + 3 * (r : ℝ) ^ 4) / (3 : ℝ) ^ (3 * r) := by
      rw [hpow]
      field_simp
    rw [hquot]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ (3 * r))).mpr
    by_cases h : r = 1
    · subst r; norm_num
    · have hr' : 2 ≤ r := by omega
      have hsquares (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ n := by
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases hh : n = 1
          · subst n; norm_num
          · have hnn : 2 ≤ n := by omega
            have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hnn
            rw [Nat.cast_succ, pow_succ (3 : ℝ) n]
            nlinarith [ih hnn, sq_nonneg ((n : ℝ) - 2)]
      have h₄ : (r : ℝ) ^ 4 ≤ (3 : ℝ) ^ (2 * r) := by
        calc
          _ = ((r : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ ((3 : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) (hsquares r hr') 2
          _ = _ := by rw [← pow_mul, Nat.mul_comm r 2]
      have hpow2 : (3 : ℝ) ^ (3 * r) = 3 ^ r * 3 ^ (2 * r) := by
        rw [← pow_add]
        congr 1
        omega
      have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        have hh := pow_le_pow_right₀ hr₁ (show 1 ≤ 4 by decide)
        simpa only [pow_one] using hh
      have h9 : (9 : ℝ) ≤ 3 ^ r := by
        have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hr'
        norm_num at hh
        exact hh
      rw [hpow2]
      nlinarith [mul_le_mul_of_nonneg_right h9 (show (0 : ℝ) ≤ 3 ^ (2 * r) by positivity)]

/-- The colour-selection part of Lemma 3.1 for an arbitrary finite law
whose expectation of the test function at the prescribed scale is nonnegative. -/
theorem selection_of_nonneg_test {Ω : Type*} [Fintype Ω] {r : ℕ} (hr : 0 < r)
    (g : Ω → Fin r → ℝ) (w : Ω → ℝ) (hw : ∀ p, 0 ≤ w p) (hmass : ∑ p, w p = 1)
    (hE : 0 ≤ ∑ p, w p * testFunction (fun i => 3 * (r : ℝ) * g p i)) :
    ∃ lam : ℝ, -1 ≤ lam ∧ ∃ j : Fin r,
      beta r * Real.exp (-(reservoirExponent r) * Real.sqrt (lam + 1)) ≤
        ∑ p ∈ Finset.univ.filter (fun p => (∀ i, -1 ≤ g p i) ∧ lam ≤ g p j), w p := by
  classical
  let R : ℝ := r
  let j₀ : Fin r := ⟨0, hr⟩
  let G (p : Ω) : Prop := ∀ i, -1 ≤ g p i
  let s := Finset.univ.filter G
  let c := cBoost r
  let C := reservoirExponent r
  let M (p : Ω) : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ (g p)
  let z (p : Ω) : ℝ := Real.sqrt (M p + 1)
  have hR : 1 ≤ R := by
    change (1 : ℝ) ≤ (r : ℝ)
    exact_mod_cast (show 1 ≤ r from hr)
  have hR0 : 0 ≤ R := by linarith
  have hsR : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  have hc : 0 ≤ c := by unfold c cBoost; positivity
  have hC : c + 1 ≤ C := by
    dsimp [c, C, cBoost, reservoirExponent]
    change 3 * R * Real.sqrt R + 1 ≤ 4 * R * Real.sqrt R
    nlinarith [mul_le_mul_of_nonneg_left hsR hR0]
  have hβ : 0 ≤ beta r := by unfold beta; positivity
  have hM (p : Ω) (j : Fin r) : g p j ≤ M p :=
    Finset.le_sup' (g p) (Finset.mem_univ j)
  have hMp (p : Ω) (hp : p ∈ s) : 0 ≤ M p + 1 := by
    have hp' := (Finset.mem_filter.mp hp).2 j₀
    linarith [hM p j₀]
  by_contra! hn
  have htail (u : ℝ) (hu : 0 ≤ u) :
      (∑ p ∈ s.filter (fun p => u ≤ z p), w p) ≤
        (beta r * R) * Real.exp (-C * u) := by
    let q (j : Fin r) (p : Ω) : Prop := G p ∧ u ^ 2 - 1 ≤ g p j
    have hpoint (p : Ω) :
        (if p ∈ s ∧ u ≤ z p then w p else 0) ≤ ∑ j, if q j p then w p else 0 := by
      split_ifs with hp
      · have hle := (Real.le_sqrt hu (hMp p hp.1)).mp hp.2
        have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
        obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r)) (g p) hne
        have hmle : M p ≤ g p j := Finset.sup'_le hne (g p) hj
        have hq : q j p := ⟨(Finset.mem_filter.mp hp.1).2, by linarith⟩
        calc
          _ = (if q j p then w p else 0) := by rw [if_pos hq]
          _ ≤ _ := Finset.single_le_sum (f := fun i : Fin r => if q i p then w p else 0)
            (fun i _ => by split <;> first | exact hw p | exact le_rfl)
            (Finset.mem_univ j)
      · exact Finset.sum_nonneg fun i _ => by split <;> first | exact hw p | exact le_rfl
    have hsingle (j : Fin r) :
        (∑ p ∈ Finset.univ.filter (q j), w p) ≤ beta r * Real.exp (-C * u) := by
      have hh := hn (u ^ 2 - 1) (by nlinarith [sq_nonneg u]) j
      change (∑ p ∈ Finset.univ.filter (q j), w p) <
        beta r * Real.exp (-C * Real.sqrt (u ^ 2 - 1 + 1)) at hh
      rw [sub_add_cancel, Real.sqrt_sq hu] at hh
      exact hh.le
    calc
      _ = ∑ p, if p ∈ s ∧ u ≤ z p then w p else 0 := by
        change (∑ p ∈ (Finset.univ.filter G).filter (fun p => u ≤ z p), w p) = _
        rw [Finset.filter_filter, Finset.sum_filter]
        simp [s]
      _ ≤ ∑ p, ∑ j, if q j p then w p else 0 := Finset.sum_le_sum fun p _ => hpoint p
      _ = ∑ j, ∑ p ∈ Finset.univ.filter (q j), w p := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _j : Fin r, beta r * Real.exp (-C * u) :=
        Finset.sum_le_sum fun j _ => hsingle j
      _ = _ := by simp [R]; ring
  have hsmall : (∑ p ∈ s, w p) ≤ beta r := by
    have hh := hn (-1) (by norm_num) j₀
    have heq : Finset.univ.filter (fun p => (∀ i, -1 ≤ g p i) ∧ -1 ≤ g p j₀) = s := by
      ext p
      simp only [s, G, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, h j₀⟩⟩
    rw [heq] at hh
    norm_num at hh
    exact hh.le
  have hmoment := finite_exp_tail_upper s w z (K := beta r * R)
    (mul_nonneg hβ hR0) hc hC (fun p _ => hw p) (fun _ _ => Real.sqrt_nonneg _) htail
  have hmoment' : (∑ p ∈ s, w p * Real.exp (c * z p)) ≤ beta r + (beta r * R) * c :=
    hmoment.trans (add_le_add_left hsmall _)
  let F (p : Ω) : ℝ := testFunction (fun i => 3 * R * g p i)
  have hin (p : Ω) (hp : G p) :
      F p ≤ (3 : ℝ) ^ r * R * Real.exp (c * z p) := by
    have hlow (i : Fin r) : -(3 * R) ≤ 3 * R * g p i := by
      have hh := mul_le_mul_of_nonneg_left (hp i) (show 0 ≤ 3 * R by positivity)
      linarith
    refine (testFunction_le_inside (fun i => 3 * R * g p i) hlow).trans ?_
    change (3 : ℝ) ^ r * R * Real.exp (∑ i, Real.sqrt (3 * R * g p i + 3 * R)) ≤ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hs3 : Real.sqrt (3 * R) ≤ 3 * Real.sqrt R := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      norm_num [Real.sqrt_le_iff]
    calc
      _ ≤ ∑ _i : Fin r, 3 * Real.sqrt R * z p := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ Real.sqrt (3 * R * (M p + 1)) := by
            apply Real.sqrt_le_sqrt
            have hh := mul_le_mul_of_nonneg_left (hM p i) (show 0 ≤ 3 * R by positivity)
            nlinarith
          _ = Real.sqrt (3 * R) * z p := Real.sqrt_mul (by positivity) _
          _ ≤ _ := mul_le_mul_of_nonneg_right hs3 (Real.sqrt_nonneg _)
      _ = _ := by simp [R, c, cBoost]; ring
  have hout (p : Ω) (hp : ¬ G p) : F p ≤ -1 := by
    obtain ⟨i, hi⟩ := not_forall.mp hp
    apply testFunction_le_outside (fun i => 3 * R * g p i) i
    have hh := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hi))
      (show 0 ≤ 3 * R by positivity)
    linarith
  let s' : Finset Ω := Finset.univ.filter (fun p => ¬ G p)
  have hsumMass : (∑ p ∈ s, w p) + ∑ p ∈ s', w p = 1 := by
    rw [show (∑ p ∈ s, w p) + ∑ p ∈ s', w p = ∑ p, w p from
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω) G w, hmass]
  have hsplit : 0 ≤ (∑ p ∈ s, w p * F p) + ∑ p ∈ s', w p * F p := by
    rw [show (∑ p ∈ s, w p * F p) + ∑ p ∈ s', w p * F p = ∑ p, w p * F p from
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Ω) G (fun p => w p * F p)]
    exact hE
  have hgood : (∑ p ∈ s, w p * F p) ≤ (3 : ℝ) ^ r * R *
      (beta r + (beta r * R) * c) := by
    have hbound := mul_le_mul_of_nonneg_left hmoment'
      (show 0 ≤ (3 : ℝ) ^ r * R by positivity)
    refine le_trans ?_ hbound
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hin p (Finset.mem_filter.mp hp).2) (hw p)
  have hbad : (∑ p ∈ s', w p * F p) ≤ -(∑ p ∈ s', w p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    simpa using mul_le_mul_of_nonneg_left (hout p (Finset.mem_filter.mp hp).2) (hw p)
  obtain ⟨h₁, h₂⟩ := constants_budget r hr
  change (3 : ℝ) ^ r * R * (beta r + (beta r * R) * c) ≤ 1 / 2 at h₂
  linarith

end RamseyGeometry


/-! Lemma 3.1 of Balister et al., arXiv:2410.17197v2, for the finite product
law of two independent draws with the same distribution. The Euclidean
coordinate type may vary by colour. -/

open scoped BigOperators

namespace RamseyGeometry

set_option maxHeartbeats 1200000 in
/-- The weighted finite-law form of the paper's geometric lemma. -/
theorem geometric_lemma {r : ℕ} (hr : 0 < r) {X : Type*} [Fintype X]
    {D : Fin r → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) :
    ∃ lam : ℝ, -1 ≤ lam ∧ ∃ j : Fin r,
      beta r * Real.exp (-(reservoirExponent r) * Real.sqrt (lam + 1)) ≤
        ∑ p ∈ Finset.univ.filter
          (fun p : X × X => (∀ i, -1 ≤ gram v i p.1 p.2) ∧ lam ≤ gram v j p.1 p.2),
          w p.1 * w p.2 := by
  classical
  have hmass' : ∑ p : X × X, w p.1 * w p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner (x : X) : (∑ y, w x * w y) = w x := by
      rw [← Finset.mul_sum, hmass, mul_one]
    simp_rw [hinner]
    exact hmass
  let v' (x : X) (i : Fin r) (k : D i) : ℝ := Real.sqrt (3 * (r : ℝ)) * v x i k
  have hscale (i : Fin r) (x y : X) :
      gram v' i x y = 3 * (r : ℝ) * gram v i x y := by
    rw [gram, gram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Real.sqrt (3 * (r : ℝ)) * v x i k) *
        (Real.sqrt (3 * (r : ℝ)) * v y i k) = _
    calc
      _ = (Real.sqrt (3 * (r : ℝ))) ^ 2 * (v x i k * v y i k) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  have hE :
      0 ≤ ∑ p : X × X, w p.1 * w p.2 *
        testFunction (fun i => 3 * (r : ℝ) * gram v i p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    simpa only [hscale] using weighted_testFunction_nonneg (gram v') w
      (weighted_mixed_moment_nonneg v' w)
  exact selection_of_nonneg_test (Ω := X × X) hr (fun p i => gram v i p.1 p.2)
    (fun p => w p.1 * w p.2) (fun p => mul_nonneg (hw p.1) (hw p.2)) hmass' hE

end RamseyGeometry


/-! The exact event of Lemma 3.1, expressed with finite product-law weights. -/

open scoped BigOperators

namespace MulticolourRamsey

/-- Balister et al., arXiv:2410.17197v2, Lemma 3.1. -/
theorem geometric_lemma_3_1 (r : ℕ) (hr : 0 < r) {X : Type*} [Fintype X]
    {D : Fin r → Type*} [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) :
    ∃ threshold : ℝ, -1 ≤ threshold ∧ ∃ i : Fin r,
      (1 / (3 : ℝ) ^ (4 * r)) * Real.exp (-(4 * (r : ℝ) * Real.sqrt r) *
        Real.sqrt (threshold + 1)) ≤
        ∑ p ∈ Finset.univ.filter
          (fun p : X × X => threshold ≤ (∑ k, v p.1 i k * v p.2 i k) ∧
            ∀ j ≠ i, -1 ≤ (∑ k, v p.1 j k * v p.2 j k)),
          w p.1 * w p.2 := by
  classical
  obtain ⟨threshold, ht, i, hi⟩ := RamseyGeometry.geometric_lemma hr v w hw hmass
  refine ⟨threshold, ht, i, ?_⟩
  have heq :
      Finset.univ.filter (fun p : X × X =>
        (∀ j, -1 ≤ RamseyGeometry.gram v j p.1 p.2) ∧
          threshold ≤ RamseyGeometry.gram v i p.1 p.2) =
      Finset.univ.filter (fun p : X × X =>
        threshold ≤ (∑ k, v p.1 i k * v p.2 i k) ∧
          ∀ j ≠ i, -1 ≤ (∑ k, v p.1 j k * v p.2 j k)) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨_, h⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, h.2, fun j _ => h.1 j⟩
    · intro hp
      obtain ⟨_, h⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ p, (fun j => ?_), h.1⟩
      by_cases he : j = i
      · subst j
        exact ht.trans h.1
      · exact h.2 j he
  rw [heq] at hi
  simpa only [RamseyGeometry.beta, RamseyGeometry.reservoirExponent] using hi

end MulticolourRamsey

end

section -- RamseyGeometryUniform


/-! A uniform finite fibre estimate for the passage from Lemma 3.1 to
Lemma 2.2 of Balister et al., arXiv:2410.17197v2, p. 9. -/

open scoped BigOperators

namespace RamseyGeometry

theorem exists_large_uniform_fibre {X : Type*} [Fintype X] [Nonempty X]
    (P : X → X → Prop) [∀ x y, Decidable (P x y)] (δ : ℝ)
    (h : δ ≤ ∑ p ∈ Finset.univ.filter (fun p : X × X => P p.1 p.2),
        (1 / (Fintype.card X : ℝ)) * (1 / (Fintype.card X : ℝ))) :
    ∃ x : X, δ * (Fintype.card X : ℝ) ≤
      ((Finset.univ.filter (P x)).card : ℝ) := by
  classical
  let N : ℝ := Fintype.card X
  have hN : 0 < N := by
    change (0 : ℝ) < Fintype.card X
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  let k (x : X) : ℝ := (Finset.univ.filter (P x)).card
  have hcount (x : X) : (∑ y, if P x y then (1 : ℝ) else 0) = k x := by
    rw [← Finset.sum_filter]
    simp [k]
  have hp : (∑ p ∈ Finset.univ.filter (fun p : X × X => P p.1 p.2),
      (1 / N) * (1 / N)) = (∑ x, k x) / (N * N) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hcount, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [one_div, mul_inv_rev]
  change δ ≤ (∑ p ∈ Finset.univ.filter (fun p : X × X => P p.1 p.2), (1 / N) * (1 / N)) at h
  rw [hp, le_div_iff₀ (mul_pos hN hN)] at h
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset X) k Finset.univ_nonempty
  refine ⟨x, ?_⟩
  have hmax : (∑ y, k y) ≤ N * k x := by
    calc
      _ ≤ ∑ _y : X, k x := Finset.sum_le_sum hx
      _ = _ := by simp [N, nsmul_eq_mul]
  have hm : N * (δ * N) ≤ N * k x := by
    have hh := h.trans hmax
    nlinarith
  exact le_of_mul_le_mul_left hm hN

end RamseyGeometry

end

section -- RamseyGeometryUniformBridge


open scoped BigOperators

namespace RamseyGeometry

/-- Fix the first uniform draw as needed in the proof of Lemma 2.2. -/
theorem exists_geometric_fibre {r : ℕ} (hr : 0 < r) {X : Type*} [Fintype X] [Nonempty X]
    {D : Fin r → Type*} [∀ i, Fintype (D i)] (v : X → ∀ i, D i → ℝ) :
    ∃ threshold : ℝ, -1 ≤ threshold ∧ ∃ i : Fin r, ∃ x : X,
      (1 / (3 : ℝ) ^ (4 * r)) * Real.exp (-(4 * (r : ℝ) * Real.sqrt r) *
        Real.sqrt (threshold + 1)) * (Fintype.card X : ℝ) ≤
        ((Finset.univ.filter (fun y : X =>
          threshold ≤ (∑ k, v x i k * v y i k) ∧
            ∀ j ≠ i, -1 ≤ (∑ k, v x j k * v y j k))).card : ℝ) := by
  classical
  let w : ℝ := 1 / (Fintype.card X : ℝ)
  have hN : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hm : (∑ _x : X, w) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    dsimp [w]
    field_simp
  obtain ⟨threshold, hthreshold, i, hi⟩ :=
    MulticolourRamsey.geometric_lemma_3_1 r hr v (fun _ => w) (fun _ => hw) hm
  let P (x y : X) : Prop :=
    threshold ≤ (∑ k, v x i k * v y i k) ∧
      ∀ j ≠ i, -1 ≤ (∑ k, v x j k * v y j k)
  obtain ⟨x, hx⟩ := exists_large_uniform_fibre P _ hi
  exact ⟨threshold, hthreshold, i, x, hx⟩

end RamseyGeometry

end

section -- RamseyGeometryOverlap


/-! The normalization identity used to deduce Lemma 2.2 from Lemma 3.1 in
Balister et al., arXiv:2410.17197v2, p. 9. -/

open scoped BigOperators

namespace RamseyGeometry

noncomputable def centeredIndicator {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (d : ℕ) (α : ℝ) (k : A) : ℝ :=
  ((if k ∈ S then 1 else 0) - ((d : ℝ) / Fintype.card A)) /
    Real.sqrt (α * (d : ℝ))

/-- Real division at zero makes the normalization the zero vector when d = 0. -/
theorem centered_overlap {A : Type*} [Fintype A] [DecidableEq A]
    (S T : Finset A) (d : ℕ) (α : ℝ) (hα : 0 < α)
    (hS : S.card = d) (hT : T.card = d) :
    (∑ k, centeredIndicator S d α k * centeredIndicator T d α k) =
      (((S ∩ T).card : ℝ) / d - ((d : ℝ) / Fintype.card A)) / α := by
  by_cases hd : d = 0
  · simp [hd, centeredIndicator]
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hN : (0 : ℝ) < Fintype.card A := by
    have hle := Finset.card_le_univ S
    rw [hS] at hle
    exact hd'.trans_le (by exact_mod_cast hle)
  let p : ℝ := (d : ℝ) / Fintype.card A
  let a (k : A) : ℝ := if k ∈ S then 1 else 0
  let b (k : A) : ℝ := if k ∈ T then 1 else 0
  have hcount (U : Finset A) : (∑ k : A, if k ∈ U then (1 : ℝ) else 0) = U.card := by
    rw [← Finset.sum_filter]
    have hU : (Finset.univ.filter (fun k : A => k ∈ U)) = U := by ext k; simp
    simp [hU]
  have ha : ∑ k, a k = (d : ℝ) := by simpa [a, hS] using hcount S
  have hb : ∑ k, b k = (d : ℝ) := by simpa [b, hT] using hcount T
  have hab : ∑ k, a k * b k = ((S ∩ T).card : ℝ) := by
    rw [← hcount (S ∩ T)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hkS : k ∈ S <;> by_cases hkT : k ∈ T <;>
      simp [a, b, Finset.mem_inter, hkS, hkT]
  have hp : (Fintype.card A : ℝ) * p = d := by
    dsimp [p]
    field_simp
  have hnum :
      ∑ k, (a k - p) * (b k - p) = ((S ∩ T).card : ℝ) - p * (d : ℝ) := by
    calc
      _ = ∑ k, (a k * b k - p * a k - p * b k + p * p) :=
        Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ha, hb, hab, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        nlinarith [congrArg (fun q : ℝ => q * p) hp]
  change (∑ k, (a k - p) / Real.sqrt (α * (d : ℝ)) *
      ((b k - p) / Real.sqrt (α * (d : ℝ)))) = (((S ∩ T).card : ℝ) / d - p) / α
  calc
    _ = (∑ k, (a k - p) * (b k - p)) / (α * (d : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt (mul_nonneg hα.le hd'.le)]
    _ = _ := by
      rw [hnum]
      field_simp

end RamseyGeometry

end

section -- RamseyDensityStep


/-! Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and
Tiba, “Upper bounds for multicolour Ramsey numbers,” arXiv:2410.17197v2,
Lemma 2.2 (pp. 4 and 9). We give the positive-degree finset version needed
in Theorem 2.1, with an arbitrary prescribed lower degree in each colour. -/

open scoped BigOperators

namespace MulticolourRamsey

/-- A common fibre of the centred neighbourhood vectors retains every colour
within its tolerance, with a selected colour satisfying the stronger bound. -/
theorem density_step_lemma_2_2 {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (X : Finset V) (hX : X.Nonempty) (Y : Fin r → Finset V)
    (N : Fin r → V → Finset V) (d : Fin r → ℕ) (α : Fin r → ℝ)
    (hd : ∀ j, 0 < d j) (hα : ∀ j, 0 < α j)
    (hdeg : ∀ x ∈ X, ∀ j, d j ≤ (N j x ∩ Y j).card) :
    ∃ (x : V) (i : Fin r) (threshold : ℝ) (X' : Finset V) (Y' : Fin r → Finset V),
      x ∈ X ∧ -1 ≤ threshold ∧ X' ⊆ X ∧
      (1 / (3 : ℝ) ^ (4 * r)) * Real.exp (-(4 * (r : ℝ) * Real.sqrt r) *
        Real.sqrt (threshold + 1)) * (X.card : ℝ) ≤ (X'.card : ℝ) ∧
      (∀ j, Y' j ⊆ N j x ∩ Y j ∧ (Y' j).card = d j) ∧
      (∀ y ∈ X', (d i : ℝ) / (Y i).card + threshold * α i ≤
        ((N i y ∩ Y' i).card : ℝ) / d i) ∧
      (∀ y ∈ X', ∀ j, (d j : ℝ) / (Y j).card - α j ≤
        ((N j y ∩ Y' j).card : ℝ) / d j) := by
  classical
  let _ : Nonempty X := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨⟨x, hx⟩⟩
  have htrim (x : X) (j : Fin r) :
      ∃ T : Finset V, T ⊆ N j x ∩ Y j ∧ T.card = d j :=
    Finset.exists_subset_card_eq (hdeg x x.property j)
  choose T hT hTd using htrim
  let S (x : X) (j : Fin r) : Finset (Y j) := (T x j).subtype (· ∈ Y j)
  have hmap (x : X) (j : Fin r) :
      (S x j).map (Function.Embedding.subtype (· ∈ Y j)) = T x j :=
    Finset.subtype_map_of_mem (fun u hu => (Finset.mem_inter.mp (hT x j hu)).2)
  have hSd (x : X) (j : Fin r) : (S x j).card = d j := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Y j)), hmap, hTd]
  let v (x : X) (j : Fin r) : Y j → ℝ :=
    RamseyGeometry.centeredIndicator (S x j) (d j) (α j)
  have hv (x y : X) (j : Fin r) :
      (∑ k, v x j k * v y j k) =
        (((T x j ∩ T y j).card : ℝ) / d j - ((d j : ℝ) / (Y j).card)) / α j := by
    have hcard : (S x j ∩ S y j).card = (T x j ∩ T y j).card := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Y j)),
        Finset.map_inter, hmap, hmap]
    simpa only [v, hcard, Fintype.card_coe] using
      RamseyGeometry.centered_overlap (S x j) (S y j) (d j) (α j)
        (hα j) (hSd x j) (hSd y j)
  obtain ⟨threshold, hthreshold, i, x, hx⟩ := RamseyGeometry.exists_geometric_fibre hr v
  let P (y : X) : Prop :=
    threshold ≤ (∑ k, v x i k * v y i k) ∧
      ∀ j ≠ i, -1 ≤ (∑ k, v x j k * v y j k)
  let F : Finset X := Finset.univ.filter P
  let X' : Finset V := F.map (Function.Embedding.subtype (· ∈ X))
  have hbound (y : X) (j : Fin r) (t : ℝ)
      (ht : t ≤ (∑ k, v x j k * v y j k)) :
      (d j : ℝ) / (Y j).card + t * α j ≤ ((N j y ∩ T x j).card : ℝ) / d j := by
    rw [hv, le_div_iff₀ (hα j)] at ht
    have hle : (T x j ∩ T y j).card ≤ (N j y ∩ T x j).card := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨hx', hy'⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hT y j hy')).1, hx'⟩
    have hd' : 0 < (d j : ℝ) := by exact_mod_cast hd j
    have hfrac := div_le_div_of_nonneg_right
      (by exact_mod_cast hle : ((T x j ∩ T y j).card : ℝ) ≤ (N j y ∩ T x j).card)
      hd'.le
    linarith
  refine ⟨x, i, threshold, X', T x, x.property, hthreshold, ?_, ?_, fun j => ⟨hT x j, hTd x j⟩,
    ?_, ?_⟩
  · intro y hy
    exact Finset.property_of_mem_map_subtype F hy
  · simpa only [X', Finset.card_map, ← Fintype.card_coe X] using hx
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    have hz' : P z := (Finset.mem_filter.mp hz).2
    exact hbound z i threshold hz'.1
  · intro y hy j
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    have hz' : P z := (Finset.mem_filter.mp hz).2
    have hlower : -1 ≤ (∑ k, v x j k * v z j k) := by
      by_cases heq : j = i
      · subst j
        exact hthreshold.trans hz'.1
      · exact hz'.2 j heq
    simpa only [Function.Embedding.subtype_apply, neg_mul, one_mul, sub_eq_add_neg] using
      hbound z j (-1) hlower

end MulticolourRamsey

end

section -- RamseyDensityFrameBridge


namespace MulticolourRamsey.BookFrame

/-- Instantiate the positive-degree density lemma with the actual minimum
degrees of a state, then carry out one stage of the book algorithm. -/
theorem exists_step {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (cutoff : ℝ)
    (hcutoff : 0 ≤ cutoff) (α : Fin r → ℝ) (hα : ∀ i, 0 < α i)
    (S : State n r) (F : Frame χ S.spine S.reservoir S.pages)
    (hX : S.reservoir.Nonempty)
    (hd : ∀ j, 0 < minDegree (neighbours χ hr j) S.reservoir (S.pages j)) :
    ∃ (S' : State n r) (i : Fin r) (bump : ℝ) (colour : Bool),
      -1 ≤ bump ∧ Step χ hr cutoff α S S' i bump colour := by
  let N (j : Fin r) := neighbours χ hr j
  let d (j : Fin r) := minDegree (N j) S.reservoir (S.pages j)
  have hdeg (x : Fin n) (hx : x ∈ S.reservoir) (j : Fin r) :
      d j ≤ (N j x ∩ S.pages j).card :=
    minDegree_le (N := N j) (Y := S.pages j) hx
  obtain ⟨x, j, bump, V, W, hx, hbump, hV, hsz, hW, hl, ha⟩ :=
    MulticolourRamsey.density_step_lemma_2_2 hr S.reservoir hX S.pages N d α hd hα hdeg
  have hWc (i : Fin r) : (W i).card = d i := (hW i).2
  have hselected (y : Fin n) (hy : y ∈ V) :
      density (N j) S.reservoir (S.pages j) + bump * α j ≤
        ((N j y ∩ W j).card : ℝ) / (W j).card := by
    rw [hWc j]
    exact hl y hy
  have hall (y : Fin n) (hy : y ∈ V) (i : Fin r) :
      density (N i) S.reservoir (S.pages i) - α i ≤
        ((N i y ∩ W i).card : ℝ) / (W i).card := by
    rw [hWc i]
    exact ha y hy i
  obtain ⟨S', i, colour, hstep⟩ :=
    step_from_density_choice χ hr cutoff hcutoff α hα S F hX hd
      x hx j bump V hV hsz W (fun i => (hW i).1) hWc hselected hall
  exact ⟨S', i, bump, colour, hbump, hstep⟩

end MulticolourRamsey.BookFrame

end

section -- RamseyBookFrameTerminal


namespace MulticolourRamsey.BookFrame

open Finset
open scoped BigOperators

theorem exists_book_of_resource_bounds {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (t m : ℕ) (ht : 2 ≤ t) (p₀ δ cutoff : ℝ) (hp₀ : 0 ≤ p₀)
    (hδ : 0 < δ) (hc : 0 ≤ cutoff) (hfloor : 0 < p₀ - 3 * δ / 4)
    (X : Finset (Fin n)) (Y : Fin r → Finset (Fin n))
    (hY : ∀ i, (Y i).Nonempty)
    (hInitial : ∀ i, p₀ ≤ density (neighbours χ hr i) X (Y i))
    (resource : ∀ (S : State n r) (B : Fin r → List ℝ),
      Accounts χ hr t p₀ δ cutoff ⟨fun _ => ∅, X, Y⟩ S B →
      (∀ i, (S.spine i).card ≤ t) →
        S.reservoir.Nonempty ∧ ∀ i, m ≤ (S.pages i).card) :
    ∃ (i : Fin r) (T V : Finset (Fin n)), T.card = t ∧ V.card = m ∧ Disjoint T V ∧
      ∀ (Q : Finset (Fin n)) (hQ : Q.card = 2), Q ⊆ T ∪ V → ¬ Q ⊆ V → χ ⟨Q, hQ⟩ = i := by
  classical
  let S₀ : State n r := ⟨fun _ => ∅, X, Y⟩
  let Goal : Prop :=
    ∃ (i : Fin r) (T V : Finset (Fin n)), T.card = t ∧ V.card = m ∧ Disjoint T V ∧
      ∀ (Q : Finset (Fin n)) (hQ : Q.card = 2), Q ⊆ T ∪ V → ¬ Q ⊆ V → χ ⟨Q, hQ⟩ = i
  suffices H : ∀ w : ℕ, ∀ (S : State n r) (B : Fin r → List ℝ), S.weight = w →
      Frame χ S.spine S.reservoir S.pages → Accounts χ hr t p₀ δ cutoff S₀ S B →
      (∀ i, (S.spine i).card ≤ t) → Goal by
    exact H S₀.weight S₀ (fun _ => []) rfl (Frame.empty χ X Y)
      (Accounts.initial χ hr t p₀ δ cutoff X Y hInitial) (by simp [S₀])
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro S B hw F A hcap
    obtain ⟨hX, hpage⟩ := resource S B A hcap
    by_cases hfin : ∃ i, t ≤ (S.spine i).card
    · obtain ⟨i, hi⟩ := hfin
      obtain ⟨T, V, hT, hV, hd, hm⟩ := F.book i t m hi (hpage i)
      exact ⟨i, T, V, hT, hV, hd, hm⟩
    · have hBefore (i : Fin r) : (S.spine i).card < t := lt_of_not_ge (fun h => hfin ⟨i, h⟩)
      have hα (i : Fin r) : 0 < tolerance χ hr t p₀ δ S i :=
        (by positivity : 0 < δ / (4 * (t : ℝ))).trans_le (A.bounds ht hp₀ hδ hc hcap i).2.1
      have hd (i : Fin r) : 0 < minDegree (neighbours χ hr i) S.reservoir (S.pages i) := by
        have hpos := hfloor.trans_le (A.bounds ht hp₀ hδ hc hcap i).1
        by_contra hi
        have hz : minDegree (neighbours χ hr i) S.reservoir (S.pages i) = 0 := by omega
        simpa [density, hz] using hpos
      obtain ⟨S', i, bump, colour, _, K⟩ := exists_step χ hr cutoff hc
        (tolerance χ hr t p₀ δ S) hα S F hX hd
      have nextCap (j : Fin r) : (S'.spine j).card ≤ t := by
        cases colour
        · rw [(K.boost_case rfl).2.1]
          exact hcap j
        · obtain ⟨hother, hselected, _, _⟩ := K.colour_case rfl
          by_cases hi : j = i
          · subst j
            rw [hselected]
            exact hBefore i
          · rw [hother j hi]
            exact hcap j
      have nextA := A.advance K ht hp₀ hδ hc hfloor.le hcap
      exact ih S'.weight (hw ▸ K.weight_lt) S' _ rfl K.frame nextA nextCap

end MulticolourRamsey.BookFrame

end

section -- RamseyBudget


/-!
The density-boost estimates in §4, Lemmas 4.3 and 4.6, of
Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba,
"Upper bounds for multicolour Ramsey numbers", arXiv:2410.17197v2,
pp. 10–12 (https://arxiv.org/html/2410.17197v2#S4).
The common premise is equation (13) for one colour.
-/

open scoped BigOperators
namespace MulticolourRamsey

private theorem boost_log_product {ι : Type*} (B : Finset ι) (f : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (hf : ∀ j ∈ B, 1 ≤ f j)
    (hprod : δ / 4 * (∏ j ∈ B, f j) ≤ 1 + δ) :
    (∏ j ∈ B, f j) ≤ 5 / δ ∧
      (∑ j ∈ B, Real.log (f j)) ≤ (7 / 3) * Real.log (1 / δ) := by
  have hprod' : (∏ j ∈ B, f j) ≤ 5 / δ := by
    apply (le_div_iff₀ hδ).2
    linarith
  refine ⟨hprod', ?_⟩
  have hfpos : ∀ j ∈ B, 0 < f j := fun j hj => zero_lt_one.trans_le (hf j hj)
  have hlogprod := Real.log_le_log (Finset.prod_pos hfpos) hprod'
  rw [Real.log_prod (fun j hj => (hfpos j hj).ne'), Real.log_div (by norm_num) hδ.ne'] at hlogprod
  have h5 : 3 * Real.log (5 : ℝ) ≤ 4 * Real.log (4 : ℝ) := by
    have hp := Real.log_le_log
      (show 0 < (5 : ℝ) ^ 3 by norm_num)
      (show (5 : ℝ) ^ 3 ≤ (4 : ℝ) ^ 4 by norm_num)
    simpa [Real.log_pow] using hp
  have h4 : Real.log 4 ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hδ).2
    linarith
  have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
    rw [Real.log_div one_ne_zero hδ.ne', Real.log_one, zero_sub]
  linarith

private theorem count_from_log_product {ι : Type*} (B : Finset ι) (lam : ι → ℝ)
    {δ t lam₀ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (ht : 0 < t)
    (h₀ : 0 < lam₀) (hlamt : lam₀ ≤ t) (hlam : ∀ j ∈ B, lam₀ ≤ lam j)
    (hsum : (∑ j ∈ B, Real.log (1 + lam j / t)) ≤ (7 / 3) * Real.log (1 / δ)) :
    (B.card : ℝ) ≤ 4 * Real.log (1 / δ) * t / lam₀ := by
  let x := lam₀ / t
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxmax : x ≤ 1 := (div_le_one ht).2 hlamt
  have hsmall : (2 / 3) * x ≤ Real.log (1 + x) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg hx)
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hxmax)]
  have hterm (j : ι) (hj : j ∈ B) : (2 / 3) * x ≤ Real.log (1 + lam j / t) := by
    apply hsmall.trans (Real.log_le_log (by positivity) _)
    dsimp [x]
    exact add_le_add_right ((div_le_div_iff_of_pos_right ht).2 (hlam j hj)) 1
  have hcount : (B.card : ℝ) * ((2 / 3) * x) ≤ (7 / 3) * Real.log (1 / δ) := by
    have hsum' := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum'
    exact hsum'.trans hsum
  have hlog : 0 ≤ Real.log (1 / δ) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).2
    linarith
  apply (le_div_iff₀ h₀).2
  have hcount' := mul_le_mul_of_nonneg_right hcount ht.le
  have hxt : x * t = lam₀ := by dsimp [x]; exact div_mul_cancel₀ _ ht.ne'
  have hbalance : (B.card : ℝ) * ((2 / 3) * x) * t = (2 / 3) * (B.card : ℝ) * lam₀ := by
    rw [← hxt]
    ring
  rw [hbalance] at hcount'
  nlinarith [mul_nonneg hlog ht.le]

private theorem individual_sqrt_bound {δ t lam₀ lam : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (h₀ : 0 < lam₀) (hsize : lam₀ ≤ δ * t)
    (hlam : lam₀ ≤ lam) (hmax : 1 + lam / t ≤ 5 / δ) :
    Real.sqrt lam ≤ (3 * t / Real.sqrt lam₀) * Real.log (1 + lam / t) := by
  let x := lam / t
  have hlampos : 0 < lam := h₀.trans_le hlam
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxt : x * t = lam := by dsimp [x]; exact div_mul_cancel₀ _ ht.ne'
  have hlog := Real.le_log_one_add_of_nonneg hx
  have hs₀ : 0 < Real.sqrt lam₀ := Real.sqrt_pos.2 h₀
  have hs : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
  suffices h : Real.sqrt lam * Real.sqrt lam₀ ≤ 3 * t * Real.log (1 + x) by
    rw [div_mul_eq_mul_div₀]
    exact (le_div_iff₀ hs₀).2 h
  by_cases hsmall : x ≤ 2
  · have hxlog : x / 2 ≤ Real.log (1 + x) := by
      apply le_trans _ hlog
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hsmall)]
    have hlamlog : lam ≤ 2 * t * Real.log (1 + x) := by
      linarith [mul_le_mul_of_nonneg_right hxlog ht.le]
    have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam) hs
    rw [Real.mul_self_sqrt hlampos.le] at hmul
    have hlog0 : 0 ≤ Real.log (1 + x) :=
      (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2)).trans hxlog
    linarith [mul_nonneg ht.le hlog0]
  · have hone : 1 ≤ Real.log (1 + x) := by
      apply le_trans _ hlog
      apply (le_div_iff₀ (by positivity)).2
      linarith
    have hlammax : lam * δ ≤ 5 * t := by
      have hxδ : (1 + x) * δ ≤ 5 := (le_div_iff₀ hδ).1 hmax
      calc
        lam * δ = x * t * δ := by rw [hxt]
        _ ≤ (1 + x) * δ * t := by nlinarith [mul_nonneg hδ.le ht.le]
        _ ≤ 5 * t := mul_le_mul_of_nonneg_right hxδ ht.le
    have hprod := mul_le_mul_of_nonneg_left hsize hlampos.le
    have hscaled := mul_le_mul_of_nonneg_right hlammax ht.le
    have hsqr : Real.sqrt lam * Real.sqrt lam₀ ≤ 3 * t := by
      rw [← Real.sqrt_mul hlampos.le]
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [sq_nonneg t]
    exact hsqr.trans (le_mul_of_one_le_right (by positivity) hone)

private theorem sqrt_from_log_product {ι : Type*} (B : Finset ι) (lam : ι → ℝ)
    {δ t lam₀ : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (h₀ : 0 < lam₀) (hsize : lam₀ ≤ δ * t) (hlam : ∀ j ∈ B, lam₀ ≤ lam j)
    (hprod : (∏ j ∈ B, (1 + lam j / t)) ≤ 5 / δ)
    (hsum : (∑ j ∈ B, Real.log (1 + lam j / t)) ≤ (7 / 3) * Real.log (1 / δ)) :
    (∑ j ∈ B, Real.sqrt (lam j)) ≤ 7 * Real.log (1 / δ) * t / Real.sqrt lam₀ := by
  classical
  have hterms (j : ι) (hj : j ∈ B) : 1 ≤ 1 + lam j / t := by
    have := div_nonneg ((h₀.trans_le (hlam j hj)).le) ht.le
    linarith
  calc
    (∑ j ∈ B, Real.sqrt (lam j)) ≤
        ∑ j ∈ B, (3 * t / Real.sqrt lam₀) * Real.log (1 + lam j / t) := by
      apply Finset.sum_le_sum
      intro j hj
      apply individual_sqrt_bound hδ ht h₀ hsize (hlam j hj)
      apply le_trans _ hprod
      have h := Finset.prod_le_prod_of_subset_of_one_le
        (f := fun k => 1 + lam k / t)
        (Finset.singleton_subset_iff.2 hj)
        (fun k hk => by simpa [Finset.mem_singleton.1 hk] using (zero_le_one.trans (hterms j hj)))
        (fun k hk _ => hterms k hk)
      simpa only [Finset.prod_singleton] using h
    _ = (3 * t / Real.sqrt lam₀) * (∑ j ∈ B, Real.log (1 + lam j / t)) := by
      rw [Finset.mul_sum]
    _ ≤ (3 * t / Real.sqrt lam₀) * ((7 / 3) * Real.log (1 / δ)) := by
      gcongr
    _ = 7 * Real.log (1 / δ) * t / Real.sqrt lam₀ := by ring

theorem density_boost_budget (ι : Type*) (B : Finset ι) (lam : ι → ℝ)
    (δ t lam₀ : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (ht : 0 < t)
    (h₀ : 0 < lam₀) (hlam : ∀ j ∈ B, lam₀ ≤ lam j)
    (hprod : δ / 4 * (∏ j ∈ B, (1 + lam j / t)) ≤ 1 + δ) :
    (lam₀ ≤ t → (B.card : ℝ) ≤ 4 * Real.log (1 / δ) * t / lam₀) ∧
      (lam₀ ≤ δ * t →
        (∑ j ∈ B, Real.sqrt (lam j)) ≤ 7 * Real.log (1 / δ) * t / Real.sqrt lam₀) := by
  have hterms (j : ι) (hj : j ∈ B) : 1 ≤ 1 + lam j / t := by
    have := div_nonneg ((h₀.trans_le (hlam j hj)).le) ht.le
    linarith
  obtain ⟨hmax, hlog⟩ := boost_log_product B (fun j => 1 + lam j / t) hδ hδmax hterms hprod
  exact ⟨fun h => count_from_log_product B lam hδ hδmax ht h₀ h hlam hlog,
    fun h => sqrt_from_log_product B lam hδ ht h₀ h hlam hmax hlog⟩

end MulticolourRamsey

#print axioms MulticolourRamsey.density_boost_budget

end

section -- RamseyBudgetParameters


/-!
Parameter estimates for equation (17), and the final cardinality bounds in
the proof of Theorem 2.1 of arXiv:2410.17197v2, §4, pp. 12–13.
-/

namespace MulticolourRamsey.BookBudget

noncomputable def scale (r : ℕ) : ℝ := 4 * (r : ℝ) * Real.sqrt r
noncomputable def beta (r : ℕ) : ℝ := 1 / (3 : ℝ) ^ (4 * r)
noncomputable def delta (p μ : ℝ) : ℝ := p / μ ^ 2
noncomputable def logBudget (p μ : ℝ) : ℝ := Real.log (1 / delta p μ)
noncomputable def rootThreshold (r : ℕ) (p μ : ℝ) : ℝ :=
  μ * logBudget p μ / (8 * scale r)
noncomputable def threshold (r : ℕ) (p μ : ℝ) : ℝ := rootThreshold r p μ ^ 2
noncomputable def boostFactor (r : ℕ) (x : ℝ) : ℝ :=
  beta r * Real.exp (-scale r * Real.sqrt (x + 1))
noncomputable def epsilon (r : ℕ) (p μ : ℝ) : ℝ :=
  boostFactor r (threshold r p μ) / (r : ℝ)

private theorem log_reciprocal_sq_le {p μ : ℝ}
    (hp : 0 < p) (hpmax : p ≤ 1) (hμ : 0 < μ) (hδmax : delta p μ ≤ 1 / 4) :
    logBudget p μ ^ 2 ≤ 16 * μ / p := by
  let q := 1 / delta p μ
  let z := Real.sqrt (Real.sqrt q)
  have hδ : 0 < delta p μ := by unfold delta; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hq₁ : 1 ≤ q := by
    dsimp [q]
    exact (le_div_iff₀ hδ).2 (by linarith)
  have hz₁ : 1 ≤ z := by
    dsimp [z]
    have hsq : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq₁
    simpa using Real.sqrt_le_sqrt hsq
  have hzz : z ^ 2 = Real.sqrt q := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h4 : z ^ 4 = q := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hzz, Real.sq_sqrt hq.le]
  have hlog : logBudget p μ = 4 * Real.log z := by
    change Real.log q = 4 * Real.log z
    rw [← h4, Real.log_pow] <;> norm_num
  have hs : Real.sqrt q ≤ μ / p := by
    apply (Real.sqrt_le_left (by positivity)).2
    dsimp [q, delta]
    rw [one_div_div]
    rw [div_pow]
    apply (div_le_div_iff₀ hp (by positivity)).2
    have hp2 : p ^ 2 ≤ p := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hpmax)]
    exact mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
  have hlog0 := Real.log_nonneg hz₁
  have hlogz : Real.log z ≤ z := by linarith [Real.log_le_sub_one_of_pos hz]
  have hlog2 := pow_le_pow_left₀ hlog0 hlogz 2
  rw [hlog]
  calc
    (4 * Real.log z) ^ 2 = 16 * (Real.log z) ^ 2 := by ring
    _ ≤ 16 * z ^ 2 := mul_le_mul_of_nonneg_left hlog2 (by norm_num)
    _ = 16 * Real.sqrt q := by rw [hzz]
    _ ≤ 16 * μ / p := by
      calc
        16 * Real.sqrt q ≤ 16 * (μ / p) := mul_le_mul_of_nonneg_left hs (by norm_num)
        _ = 16 * μ / p := by ring

structure Parameters (r t : ℕ) (p μ : ℝ) : Prop where
  scale_pos : 0 < scale r
  scale_sq : scale r ^ 2 = 16 * (r : ℝ) ^ 3
  delta_pos : 0 < delta p μ
  delta_small : delta p μ ≤ 1 / 4
  log_large : 1 ≤ logBudget p μ
  threshold_root : Real.sqrt (threshold r p μ) = rootThreshold r p μ
  root_large : 32 ≤ rootThreshold r p μ
  threshold_large : 1024 ≤ threshold r p μ
  threshold_le : threshold r p μ ≤ delta p μ * (t : ℝ)
  time_large : 2 ≤ t
  threshold_identity : threshold r p μ * (1024 * (r : ℝ) ^ 3) =
    μ ^ 2 * logBudget p μ ^ 2

theorem parameters (r t : ℕ) (p μ : ℝ) (hr : 0 < r)
    (hp : 0 < p) (hpmax : p ≤ 1) (hμ : 1024 * (r : ℝ) ^ 3 ≤ μ)
    (ht : μ ^ 5 / p ^ 2 ≤ (t : ℝ)) : Parameters r t p μ := by
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr₃ : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr₁
  have hμ₁ : 1024 ≤ μ := by linarith
  have hμpos : 0 < μ := by linarith
  have hμsq : 4 ≤ μ ^ 2 := by nlinarith [sq_nonneg (μ - 2)]
  have hspos : 0 < scale r := by unfold scale; positivity
  have hssq : scale r ^ 2 = 16 * (r : ℝ) ^ 3 := by
    unfold scale
    rw [mul_pow, Real.sq_sqrt hrpos.le]
    ring
  have hδpos : 0 < delta p μ := by unfold delta; positivity
  have hδsmall : delta p μ ≤ 1 / 4 := by
    unfold delta
    apply (div_le_iff₀ (by positivity : 0 < μ ^ 2)).2
    linarith
  have hloglarge : 1 ≤ logBudget p μ := by
    have hmono : Real.log 4 ≤ logBudget p μ := by
      apply Real.log_le_log (by norm_num)
      exact (le_div_iff₀ hδpos).2 (by linarith)
    have hlog4 := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
    norm_num at hlog4
    linarith
  have hsupper : scale r ≤ 4 * (r : ℝ) ^ 3 := by
    have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hrpos.le (sub_nonneg.mpr hr₁)]
    have hsr : Real.sqrt (r : ℝ) ≤ (r : ℝ) := (Real.sqrt_le_left hrpos.le).2 hr2
    have hr3 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (r : ℝ)) (sub_nonneg.mpr hr₁)]
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_left hsr hrpos.le]
  have hklarge : 32 ≤ rootThreshold r p μ := by
    unfold rootThreshold
    apply (le_div_iff₀ (by positivity)).2
    have hmul := le_mul_of_one_le_right hμpos.le hloglarge
    linarith
  have hkpos : 0 < rootThreshold r p μ := by linarith
  have hthreshold : 1024 ≤ threshold r p μ := by
    unfold threshold
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hklarge 2
    norm_num at h
    exact h
  have hid : threshold r p μ * (1024 * (r : ℝ) ^ 3) = μ ^ 2 * logBudget p μ ^ 2 := by
    have hden : (8 * scale r) ^ 2 = 1024 * (r : ℝ) ^ 3 := by
      rw [mul_pow, hssq]
      ring
    unfold threshold rootThreshold
    rw [div_pow, ← hden, div_mul_cancel₀ _ (by positivity), mul_pow]
  have hlog_sq := log_reciprocal_sq_le hp hpmax hμpos hδsmall
  have hlam_budget : threshold r p μ ≤ μ ^ 3 / p := by
    have hsbound := mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg μ)
    have hc : 16 ≤ 1024 * (r : ℝ) ^ 3 := by linarith
    have hcomp := mul_le_mul_of_nonneg_right hc (show 0 ≤ μ ^ 3 / p by positivity)
    apply (le_of_mul_le_mul_right _ (show 0 < 1024 * (r : ℝ) ^ 3 by positivity))
    calc
      threshold r p μ * (1024 * (r : ℝ) ^ 3) = μ ^ 2 * logBudget p μ ^ 2 := hid
      _ ≤ μ ^ 2 * (16 * μ / p) := hsbound
      _ = 16 * (μ ^ 3 / p) := by ring
      _ ≤ (μ ^ 3 / p) * (1024 * (r : ℝ) ^ 3) := by linarith
  have htime : threshold r p μ ≤ delta p μ * (t : ℝ) := by
    calc
      threshold r p μ ≤ μ ^ 3 / p := hlam_budget
      _ = delta p μ * (μ ^ 5 / p ^ 2) := by
        unfold delta
        field_simp
      _ ≤ delta p μ * (t : ℝ) := mul_le_mul_of_nonneg_left ht hδpos.le
  have htBig : (2 : ℝ) ≤ (t : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hδsmall (show (0 : ℝ) ≤ (t : ℝ) by positivity)
    linarith
  exact ⟨hspos, hssq, hδpos, hδsmall, hloglarge, Real.sqrt_sq hkpos.le,
    hklarge, hthreshold, htime, by exact_mod_cast htBig, hid⟩

end MulticolourRamsey.BookBudget

#print axioms MulticolourRamsey.BookBudget.parameters

end

section -- RamseyBudgetPages


open scoped BigOperators

namespace MulticolourRamsey.BookBudget

theorem boost_count_cost {ι : Type*} (r t : ℕ) (p μ : ℝ)
    (B : Finset ι) (lam : ι → ℝ) (hr : 0 < r) (hp : 0 < p) (hpmax : p ≤ 1)
    (hμ : 1024 * (r : ℝ) ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ (t : ℝ))
    (hlam : ∀ j ∈ B, threshold r p μ ≤ lam j)
    (hprod : delta p μ / 4 * (∏ j ∈ B, (1 + lam j / (t : ℝ))) ≤ 1 + delta p μ) :
    B.card ≤ t ∧
      (B.card : ℝ) * Real.log (1 / p) ≤ (4096 * (r : ℝ) ^ 3 / μ ^ 2) * (t : ℝ) := by
  have H := parameters r t p μ hr hp hpmax hμ ht
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr₃ : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr₁
  have hμ₁ : 1024 ≤ μ := by linarith
  have hμpos : 0 < μ := by linarith
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have := H.time_large
    exact_mod_cast (show 0 < t by omega)
  have hthresholdpos : 0 < threshold r p μ := by linarith [H.threshold_large]
  have hthresholdt : threshold r p μ ≤ (t : ℝ) := by
    have h := mul_le_mul_of_nonneg_right H.delta_small htpos.le
    linarith [H.threshold_le]
  have h := (density_boost_budget ι B lam _ _ _ H.delta_pos H.delta_small htpos hthresholdpos hlam hprod).1 hthresholdt
  change (B.card : ℝ) ≤ 4 * logBudget p μ * (t : ℝ) / threshold r p μ at h
  have hc := (le_div_iff₀ hthresholdpos).1 h
  have hD : 0 ≤ 1024 * (r : ℝ) ^ 3 := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hc hD
  have hsimpl : (B.card : ℝ) * threshold r p μ * (1024 * (r : ℝ) ^ 3) =
      (B.card : ℝ) * (μ ^ 2 * logBudget p μ ^ 2) := by
    rw [mul_assoc, H.threshold_identity]
  rw [hsimpl] at hscaled
  have hLogPos : 0 < logBudget p μ := by linarith [H.log_large]
  have hcost : (B.card : ℝ) * logBudget p μ * μ ^ 2 ≤
      4096 * (r : ℝ) ^ 3 * (t : ℝ) := by
    apply le_of_mul_le_mul_right _ hLogPos
    nlinarith only [hscaled]
  have hcoef : 4096 * (r : ℝ) ^ 3 ≤ μ ^ 2 := by
    have hμ4 := mul_le_mul_of_nonneg_right hμ (show (0 : ℝ) ≤ 4 by norm_num)
    have hμ4' := mul_le_mul_of_nonneg_left (show 4 ≤ μ by linarith) hμpos.le
    linarith
  have hB : (B.card : ℝ) ≤ (t : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < μ ^ 2 by positivity)
    have hcl := mul_le_mul_of_nonneg_left H.log_large
      (show (0 : ℝ) ≤ (B.card : ℝ) by positivity)
    have hcls := mul_le_mul_of_nonneg_right hcl (sq_nonneg μ)
    nlinarith [mul_le_mul_of_nonneg_right hcoef htpos.le]
  have hlogp : Real.log (1 / p) ≤ logBudget p μ := by
    apply Real.log_le_log (by positivity)
    unfold delta
    rw [one_div_div]
    apply (div_le_div_iff_of_pos_right hp).2
    nlinarith [sq_nonneg (μ - 1)]
  refine ⟨by exact_mod_cast hB, ?_⟩
  rw [div_mul_eq_mul_div₀]
  apply (le_div_iff₀ (by positivity : 0 < μ ^ 2)).2
  have h := mul_le_mul_of_nonneg_left hlogp (show (0 : ℝ) ≤ (B.card : ℝ) by positivity)
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg μ)).trans hcost

private theorem page_log_loss {μ : ℝ} (hμ : 1024 ≤ μ) :
    -(1 / μ ^ 2) ≤ Real.log (1 - 3 / (4 * μ ^ 2)) := by
  have hs : (4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg (μ - 2)]
  have hq : 0 < 1 - (3 : ℝ) / (4 * μ ^ 2) :=
    sub_pos.2 ((div_lt_one (by positivity : 0 < 4 * μ ^ 2)).2 (by linarith))
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hq)
  have hμpos : 0 < μ := by linarith
  have hinv : (1 : ℝ) / (1 - 3 / (4 * μ ^ 2)) ≤ 1 + 1 / μ ^ 2 := by
    apply (div_le_iff₀ hq).2
    have heq : (1 + 1 / μ ^ 2) * (1 - 3 / (4 * μ ^ 2)) - 1 =
        (μ ^ 2 - 3) / (4 * μ ^ 4) := by
      field_simp [hμpos.ne'] <;> ring
    have h : 0 ≤ (μ ^ 2 - 3) / (4 * μ ^ 4) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  rw [inv_eq_one_div]
  linarith

theorem pages_at_least {ι : Type*} (r t a : ℕ) (p μ p₀ Y₀ Y m : ℝ)
    (B : Finset ι) (lam : ι → ℝ) (hr : 0 < r) (hp : 0 < p) (hpmax : p ≤ 1)
    (hμ : 1024 * (r : ℝ) ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ (t : ℝ))
    (ha : a ≤ t) (hp₀ : p ≤ p₀) (hm : 0 ≤ m)
    (hlam : ∀ j ∈ B, threshold r p μ ≤ lam j)
    (hprod : delta p μ / 4 * (∏ j ∈ B, (1 + lam j / (t : ℝ))) ≤ 1 + delta p μ)
    (hY₀ : (Real.exp (8192 * (r : ℝ) ^ 3 / μ ^ 2) / p) ^ t * m ≤ Y₀)
    (hY : (p₀ - 3 * delta p μ / 4) ^ (a + B.card) * Y₀ ≤ Y) :
    m ≤ Y := by
  obtain ⟨hB, hcost⟩ := boost_count_cost r t p μ B lam hr hp hpmax hμ ht hlam hprod
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr₃ : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr₁
  have hμ₁ : 1024 ≤ μ := by linarith
  have hμpos : 0 < μ := by linarith
  have hμsq : 0 < μ ^ 2 := by positivity
  let u := 1 - 3 / (4 * μ ^ 2)
  let q := p * u
  let k := 8192 * (r : ℝ) ^ 3 / μ ^ 2
  have hsmall : 3 < 4 * μ ^ 2 := by nlinarith [sq_nonneg (μ - 2)]
  have hu : 0 < u :=
    sub_pos.2 ((div_lt_one (by positivity : 0 < 4 * μ ^ 2)).2 hsmall)
  have hq : 0 < q := mul_pos hp hu
  have hqeq : q = p - 3 * delta p μ / 4 := by
    unfold delta
    dsimp [q, u]
    ring
  have hq₀ : q ≤ p₀ - 3 * delta p μ / 4 := by rw [hqeq]; linarith
  have hlogu : -(1 / μ ^ 2) ≤ Real.log u := page_log_loss hμ₁
  have htpos : (0 : ℝ) ≤ (t : ℝ) := by positivity
  have hsum : (a : ℝ) + (B.card : ℝ) ≤ 2 * (t : ℝ) := by
    have haR : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ha
    have hBR : (B.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hB
    linarith
  have hlogpinv : 0 ≤ Real.log (1 / p) :=
    Real.log_nonneg ((le_div_iff₀ hp).2 (by linarith))
  have hploss : ((a : ℝ) + (B.card : ℝ)) * Real.log (1 / p) ≤
      (t : ℝ) * Real.log (1 / p) + (4096 * (r : ℝ) ^ 3 / μ ^ 2) * (t : ℝ) := by
    have haR : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ha
    linarith [mul_le_mul_of_nonneg_right haR hlogpinv]
  have huloss : - (2 * (t : ℝ) / μ ^ 2) ≤
      ((a : ℝ) + (B.card : ℝ)) * Real.log u := by
    have hlower := mul_le_mul_of_nonneg_left hlogu
      (show 0 ≤ (a : ℝ) + (B.card : ℝ) by positivity)
    have hupper := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 1 / μ ^ 2 by positivity)
    calc
      -(2 * (t : ℝ) / μ ^ 2) = -(2 * (t : ℝ) * (1 / μ ^ 2)) := by ring
      _ ≤ -(((a : ℝ) + (B.card : ℝ)) * (1 / μ ^ 2)) := neg_le_neg hupper
      _ = ((a : ℝ) + (B.card : ℝ)) * -(1 / μ ^ 2) := by ring
      _ ≤ _ := hlower
  have hmargin : 2 * (t : ℝ) / μ ^ 2 + (4096 * (r : ℝ) ^ 3 / μ ^ 2) * (t : ℝ) ≤
      k * (t : ℝ) := by
    dsimp [k]
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4096 * (r : ℝ) ^ 3 by linarith)
      (show 0 ≤ (t : ℝ) / μ ^ 2 by positivity)
    calc
      2 * (t : ℝ) / μ ^ 2 + (4096 * (r : ℝ) ^ 3 / μ ^ 2) * (t : ℝ) =
          2 * ((t : ℝ) / μ ^ 2) + 4096 * (r : ℝ) ^ 3 * ((t : ℝ) / μ ^ 2) := by ring
      _ ≤ 4096 * (r : ℝ) ^ 3 * ((t : ℝ) / μ ^ 2) +
          4096 * (r : ℝ) ^ 3 * ((t : ℝ) / μ ^ 2) := add_le_add_left h _
      _ = _ := by ring
  have hnet : 0 ≤ ((a : ℝ) + (B.card : ℝ)) * Real.log q +
      (t : ℝ) * Real.log (Real.exp k / p) := by
    have hpinv : Real.log (1 / p) = -Real.log p := by
      rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub]
    rw [show Real.log q = Real.log p + Real.log u from Real.log_mul hp.ne' hu.ne',
      Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    rw [hpinv] at hploss
    linarith
  have hpower : 1 ≤ q ^ (a + B.card) * (Real.exp k / p) ^ t := by
    rw [← Real.exp_log hq, ← Real.exp_log (show 0 < Real.exp k / p by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [Nat.cast_add]
    exact Real.one_le_exp_iff.mpr hnet
  have hYpos : 0 ≤ Y₀ := (mul_nonneg (by positivity) hm).trans hY₀
  have hstart : (Real.exp k / p) ^ t * m ≤ Y₀ := hY₀
  calc
    m = 1 * m := (one_mul m).symm
    _ ≤ q ^ (a + B.card) * (Real.exp k / p) ^ t * m := mul_le_mul_of_nonneg_right hpower hm
    _ = q ^ (a + B.card) * ((Real.exp k / p) ^ t * m) := by ring
    _ ≤ q ^ (a + B.card) * Y₀ := mul_le_mul_of_nonneg_left hstart (by positivity)
    _ ≤ (p₀ - 3 * delta p μ / 4) ^ (a + B.card) * Y₀ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hq₀ _) hYpos
    _ ≤ Y := hY

theorem pages_at_least_list (r t a : ℕ) (p μ p₀ Y₀ Y m : ℝ)
    (B : List ℝ) (hr : 0 < r) (hp : 0 < p) (hpmax : p ≤ 1)
    (hμ : 1024 * (r : ℝ) ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ (t : ℝ))
    (ha : a ≤ t) (hp₀ : p ≤ p₀) (hm : 0 ≤ m)
    (hlam : ∀ x ∈ B, threshold r p μ ≤ x)
    (hprod : delta p μ / 4 * (B.map (fun x => 1 + x / (t : ℝ))).prod ≤ 1 + delta p μ)
    (hY₀ : (Real.exp (8192 * (r : ℝ) ^ 3 / μ ^ 2) / p) ^ t * m ≤ Y₀)
    (hY : (p₀ - 3 * delta p μ / 4) ^ (a + B.length) * Y₀ ≤ Y) :
    m ≤ Y := by
  let J : Finset (Fin B.length) := Finset.univ
  let lam (j : Fin B.length) : ℝ := B[j.val]
  have hterm (j : Fin B.length) (hj : j ∈ J) : threshold r p μ ≤ lam j :=
    hlam _ (List.getElem_mem j.isLt)
  have hmult : delta p μ / 4 * (∏ j ∈ J, (1 + lam j / (t : ℝ))) ≤ 1 + delta p μ := by
    have hprod_eq := Fin.prod_univ_fun_getElem B (fun x : ℝ => 1 + x / (t : ℝ))
    change (∏ j ∈ J, (1 + lam j / (t : ℝ))) = _ at hprod_eq
    rwa [hprod_eq]
  exact pages_at_least r t a p μ p₀ Y₀ Y m J lam hr hp hpmax hμ ht ha hp₀ hm hterm hmult hY₀
    (by simpa [J] using hY)

end MulticolourRamsey.BookBudget

#print axioms MulticolourRamsey.BookBudget.pages_at_least_list

end

section -- RamseyBudgetReservoir


open scoped BigOperators

namespace MulticolourRamsey.BookBudget

private theorem beta_pos (r : ℕ) : 0 < beta r := by unfold beta; positivity

theorem epsilon_pos {r : ℕ} (hr : 0 < r) (p μ : ℝ) : 0 < epsilon r p μ := by
  unfold epsilon boostFactor
  exact div_pos (mul_pos (beta_pos r) (Real.exp_pos _)) (by positivity)

private theorem epsilon_le_beta {r : ℕ} (hr : 0 < r) (p μ : ℝ)
    (Cpos : 0 ≤ scale r) : epsilon r p μ ≤ beta r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  unfold epsilon boostFactor
  apply (div_le_iff₀ hrpos).2
  have hE : Real.exp (-scale r * Real.sqrt (threshold r p μ + 1)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg Cpos (Real.sqrt_nonneg (threshold r p μ + 1))]
  have h := mul_le_mul_of_nonneg_left hE (beta_pos r).le
  have h₁ := mul_le_mul_of_nonneg_left hr₁ (beta_pos r).le
  linarith

private theorem epsilon_log_bound {r t : ℕ} {p μ : ℝ} (hr : 0 < r) (H : Parameters r t p μ) :
    -(μ * logBudget p μ / 4) ≤ Real.log (epsilon r p μ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hCr : 4 * (r : ℝ) ≤ scale r := by
    have hsqrt : 1 ≤ Real.sqrt (r : ℝ) := by simpa using Real.sqrt_le_sqrt hr₁
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hrpos.le]
  have hK : 0 ≤ rootThreshold r p μ := by linarith [H.root_large]
  have hKlim : Real.sqrt (threshold r p μ + 1) ≤ rootThreshold r p μ + 1 := by
    apply (Real.sqrt_le_left (by linarith)).2
    unfold threshold
    nlinarith
  have hCrK := mul_le_mul_of_nonneg_left H.root_large H.scale_pos.le
  have hlog3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  have hlogr := Real.log_le_sub_one_of_pos hrpos
  have h3 := mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ 4 * (r : ℝ) by positivity)
  have hL : 4 * (r : ℝ) * Real.log 3 + Real.log (r : ℝ) + scale r ≤
      scale r * rootThreshold r p μ := by linarith
  have hT : scale r * rootThreshold r p μ = μ * logBudget p μ / 8 := by
    unfold rootThreshold
    field_simp [H.scale_pos.ne']
  have hb : Real.log (beta r) = -(4 * (r : ℝ) * Real.log 3) := by
    unfold beta
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow]
    push_cast
    ring
  unfold epsilon boostFactor
  rw [Real.log_div (mul_pos (beta_pos r) (Real.exp_pos _)).ne' hrpos.ne',
    Real.log_mul (beta_pos r).ne' (Real.exp_pos _).ne', Real.log_exp, hb]
  linarith [mul_le_mul_of_nonneg_left hKlim H.scale_pos.le]

private theorem log_boost_list {r t : ℕ} {p μ : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hpmax : p ≤ 1) (hμ : 1024 * (r : ℝ) ^ 3 ≤ μ)
    (ht : μ ^ 5 / p ^ 2 ≤ (t : ℝ)) (B : List ℝ)
    (hB : ∀ x ∈ B, threshold r p μ ≤ x)
    (hprod : delta p μ / 4 * (B.map (fun x => 1 + x / (t : ℝ))).prod ≤ 1 + delta p μ) :
    -(μ * logBudget p μ / 4) * (t : ℝ) - (64 * scale r ^ 2 / μ) * (t : ℝ) ≤
      Real.log ((B.map (boostFactor r)).prod) := by
  have H := parameters r t p μ hr hp hpmax hμ ht
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr₃ : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr₁
  have hμpos : 0 < μ := by linarith
  have hL : 0 < logBudget p μ := by linarith [H.log_large]
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have := H.time_large
    exact_mod_cast (show 0 < t by omega)
  have hthreshold : 0 < threshold r p μ := by linarith [H.threshold_large]
  let J : Finset (Fin B.length) := Finset.univ
  let lam (j : Fin B.length) : ℝ := B[j.val]
  have hterm (j : Fin B.length) (hj : j ∈ J) : threshold r p μ ≤ lam j :=
    hB _ (List.getElem_mem j.isLt)
  have hmult : delta p μ / 4 * (∏ j ∈ J, (1 + lam j / (t : ℝ))) ≤ 1 + delta p μ := by
    have hprod_eq := Fin.prod_univ_fun_getElem B (fun x : ℝ => 1 + x / (t : ℝ))
    change (∏ j ∈ J, (1 + lam j / (t : ℝ))) = _ at hprod_eq
    rwa [hprod_eq]
  obtain ⟨hcnt, _⟩ := boost_count_cost r t p μ J lam hr hp hpmax hμ ht hterm hmult
  have hlen : (B.length : ℝ) ≤ (t : ℝ) := by
    have hlen' : B.length ≤ t := by simpa [J] using hcnt
    exact_mod_cast hlen'
  have hsum := (density_boost_budget (Fin B.length) J lam _ _ _ H.delta_pos H.delta_small
    htpos hthreshold hterm hmult).2 H.threshold_le
  have hroot : 0 < rootThreshold r p μ := by linarith [H.root_large]
  have hplus : (∑ j ∈ J, Real.sqrt (lam j + 1)) ≤
      (64 * scale r / μ) * (t : ℝ) := by
    have hmono (j : Fin B.length) (hj : j ∈ J) :
        Real.sqrt (lam j + 1) ≤ (8 / 7) * Real.sqrt (lam j) := by
      have hb := (H.threshold_large.trans (hterm j hj))
      have hz : 0 ≤ lam j := by linarith
      apply (Real.sqrt_le_left (by positivity)).2
      rw [mul_pow, Real.sq_sqrt hz]
      norm_num
      linarith
    calc
      (∑ j ∈ J, Real.sqrt (lam j + 1)) ≤
          ∑ j ∈ J, (8 / 7) * Real.sqrt (lam j) := Finset.sum_le_sum hmono
      _ = (8 / 7) * (∑ j ∈ J, Real.sqrt (lam j)) := by rw [Finset.mul_sum]
      _ ≤ (8 / 7) * (7 * logBudget p μ * (t : ℝ) / rootThreshold r p μ) := by
        rw [← H.threshold_root]
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (64 * scale r / μ) * (t : ℝ) := by
        unfold rootThreshold
        field_simp [hμpos.ne', hL.ne', H.scale_pos.ne'] <;> ring
  have hεβ := Real.log_le_log (epsilon_pos hr p μ) (epsilon_le_beta hr p μ H.scale_pos.le)
  have hb : -(μ * logBudget p μ / 4) ≤ Real.log (beta r) :=
    (epsilon_log_bound hr H).trans hεβ
  have hs (j : Fin B.length) (hj : j ∈ J) :
      -(μ * logBudget p μ / 4) - scale r * Real.sqrt (lam j + 1) ≤
      Real.log (boostFactor r (lam j)) := by
    unfold boostFactor
    rw [Real.log_mul (beta_pos r).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  have hsum' := Finset.sum_le_sum hs
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum'
  have hcard : J.card = B.length := by simp [J]
  rw [hcard] at hsum'
  have hneg : -(μ * logBudget p μ / 4) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hlen' := mul_le_mul_of_nonpos_right hlen hneg
  have hplus' := mul_le_mul_of_nonneg_left hplus H.scale_pos.le
  have hlogprod : Real.log ((B.map (boostFactor r)).prod) =
      (∑ j ∈ J, Real.log (boostFactor r (lam j))) := by
    have he := Fin.prod_univ_fun_getElem B (boostFactor r)
    change (∏ j ∈ J, boostFactor r (lam j)) = _ at he
    rw [← he]
    apply Real.log_prod
    intro j hj
    unfold boostFactor
    exact (mul_pos (beta_pos r) (Real.exp_pos _)).ne'
  rw [hlogprod]
  calc
    -(μ * logBudget p μ / 4) * (t : ℝ) - (64 * scale r ^ 2 / μ) * (t : ℝ) =
        (t : ℝ) * -(μ * logBudget p μ / 4) - scale r * ((64 * scale r / μ) * (t : ℝ)) := by
      ring
    _ ≤ (B.length : ℝ) * -(μ * logBudget p μ / 4) -
        scale r * (∑ j ∈ J, Real.sqrt (lam j + 1)) := sub_le_sub hlen' hplus'
    _ ≤ _ := hsum'

theorem reservoir_positive (r t c : ℕ) (p μ X₀ X : ℝ)
    (boosts : Fin r → List ℝ) (hr : 0 < r) (hp : 0 < p) (hpmax : p ≤ 1)
    (hμ : 1024 * (r : ℝ) ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ (t : ℝ))
    (hc : c ≤ r * t) (hB : ∀ i x, x ∈ boosts i → threshold r p μ ≤ x)
    (hprod : ∀ i, delta p μ / 4 * ((boosts i).map (fun x => 1 + x / (t : ℝ))).prod ≤ 1 + delta p μ)
    (hX₀ : (μ ^ 2 / p) ^ (μ * (r : ℝ) * (t : ℝ)) ≤ X₀)
    (hX : epsilon r p μ ^ c * (∏ i, ((boosts i).map (boostFactor r)).prod) * X₀ - (c : ℝ) ≤ X) :
    0 < X := by
  have H := parameters r t p μ hr hp hpmax hμ ht
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr₃ : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr₁
  have hμ₁ : 1024 ≤ μ := by linarith
  have hμpos : 0 < μ := by linarith
  have hLpos : 0 < logBudget p μ := by linarith [H.log_large]
  have hε := epsilon_pos hr p μ
  let P (i : Fin r) := ((boosts i).map (boostFactor r)).prod
  have hP (i : Fin r) : 0 < P i := by
    dsimp [P]
    rw [← Fin.prod_univ_fun_getElem (boosts i) (boostFactor r)]
    exact Finset.prod_pos (fun _ _ => mul_pos (beta_pos r) (Real.exp_pos _))
  have hPlower (i : Fin r) : -(μ * logBudget p μ / 4) * (t : ℝ) -
      (64 * scale r ^ 2 / μ) * (t : ℝ) ≤ Real.log (P i) :=
    log_boost_list hr hp hpmax hμ ht (boosts i) (hB i) (hprod i)
  have hbases : Real.log (μ ^ 2 / p) = logBudget p μ := by
    unfold logBudget delta
    rw [one_div_div]
  rw [Real.rpow_def_of_pos (by positivity), hbases] at hX₀
  have hXpos : 0 < X₀ := (Real.exp_pos _).trans_le hX₀
  have hlogX : logBudget p μ * (μ * (r : ℝ) * (t : ℝ)) ≤ Real.log X₀ := by
    have h := Real.log_le_log (Real.exp_pos _) hX₀
    rwa [Real.log_exp] at h
  have hcR : (c : ℝ) ≤ (r : ℝ) * (t : ℝ) := by exact_mod_cast hc
  have hεbound := mul_le_mul_of_nonneg_left (epsilon_log_bound hr H)
    (show (0 : ℝ) ≤ (c : ℝ) by positivity)
  have hεtime := mul_le_mul_of_nonpos_right hcR
    (neg_nonpos.mpr (show 0 ≤ μ * logBudget p μ / 4 by positivity))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun i _ => hPlower i)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
  have hCcost : (64 * scale r ^ 2 / μ) ≤ 1 := by
    apply (div_le_one hμpos).2
    rw [H.scale_sq]
    linarith
  have hT : 0 ≤ (r : ℝ) * (t : ℝ) := by positivity
  have hres : (r : ℝ) * (t : ℝ) ≤
      Real.log (epsilon r p μ ^ c * (∏ i, P i) * X₀) := by
    rw [Real.log_mul (mul_pos (pow_pos hε _) (Finset.prod_pos fun i _ => hP i)).ne' hXpos.ne',
      Real.log_mul (pow_pos hε _).ne' (Finset.prod_pos fun i _ => hP i).ne',
      Real.log_pow, Real.log_prod (fun i _ => (hP i).ne')]
    have hcoef : 4 ≤ μ * logBudget p μ := by
      have hμL := le_mul_of_one_le_right hμpos.le H.log_large
      linarith
    have hc' := mul_le_mul_of_nonneg_right hCcost hT
    have hμ' := mul_le_mul_of_nonneg_right hcoef hT
    linarith
  have hfinish : (c : ℝ) + 1 ≤ epsilon r p μ ^ c * (∏ i, P i) * X₀ := by
    calc
      (c : ℝ) + 1 ≤ (r : ℝ) * (t : ℝ) + 1 := by linarith
      _ ≤ Real.exp ((r : ℝ) * (t : ℝ)) := Real.add_one_le_exp _
      _ ≤ Real.exp (Real.log (epsilon r p μ ^ c * (∏ i, P i) * X₀)) := Real.exp_le_exp.mpr hres
      _ = epsilon r p μ ^ c * (∏ i, P i) * X₀ := by
        exact Real.exp_log (mul_pos (mul_pos (pow_pos hε _) (Finset.prod_pos fun i _ => hP i)) hXpos)
  change epsilon r p μ ^ c * (∏ i, P i) * X₀ - (c : ℝ) ≤ X at hX
  linarith

end MulticolourRamsey.BookBudget

#print axioms MulticolourRamsey.BookBudget.reservoir_positive

end

section -- RamseyBookFrameFull


namespace MulticolourRamsey.BookFrame

open Finset BookBudget
open scoped BigOperators

theorem common_reservoir_book (n r : ℕ) (hr : 0 < r)
    (χ : {S : Finset (Fin n) // S.card = 2} → Fin r) (W : Finset (Fin n))
    (p μ : ℝ) (t m : ℕ) (hp : 0 < p)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ (t : ℝ))
    (hdegree : ∀ (i : Fin r) (b : Fin n), b ∈ W →
      p * (W.card : ℝ) ≤
        (((W.erase b).filter (fun u =>
          (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i)).card : ℝ))
    (hX : (μ ^ 2 / p) ^ (μ * (r : ℝ) * (t : ℝ)) ≤ (W.card : ℝ))
    (hY : (Real.exp (2 ^ 13 * (r : ℝ) ^ 3 / μ ^ 2) / p) ^ t * (m : ℝ) ≤ (W.card : ℝ)) :
    ∃ (j : Fin r) (T V : Finset (Fin n)), T.card = t ∧ V.card = m ∧ Disjoint T V ∧
      ∀ (S : Finset (Fin n)) (hS : S.card = 2),
        S ⊆ T ∪ V → ¬ S ⊆ V → χ ⟨S, hS⟩ = j := by
  classical
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hbig : 1024 * (r : ℝ) ^ 3 ≤ μ := by norm_num at hμ ⊢; exact hμ
  have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1
  have hμbig : (1024 : ℝ) ≤ μ := by linarith
  have hμpos : 0 < μ := by linarith
  have hWpos : 0 < (W.card : ℝ) := (Real.rpow_pos_of_pos (by positivity) _).trans_le hX
  have hW : W.Nonempty := card_pos.mp (by exact_mod_cast hWpos)
  have hlocal (i : Fin r) (b : Fin n) (hb : b ∈ W) :
      p ≤ ((neighbours χ hr i b ∩ W).card : ℝ) / W.card := by
    refine (le_div_iff₀ hWpos).2 ?_
    have he : neighbours χ hr i b ∩ W =
        (W.erase b).filter (fun u =>
          (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i) := by
      ext u
      by_cases h : b = u
      · subst u; simp [neighbours]
      · have hn : u ≠ b := Ne.symm h
        simp [neighbours, colourFrom, h, hn, and_comm]
    rw [he]
    exact hdegree i b hb
  have hinitial (i : Fin r) : p ≤ density (neighbours χ hr i) W W :=
    le_density (neighbours χ hr i) hW (hlocal i) (Or.inl hW)
  have hpmax : p ≤ 1 := (hinitial ⟨0, hr⟩).trans (density_le_one _ _ _)
  have P := parameters r t p μ hr hp hpmax hbig ht
  have hcutoff : 0 ≤ threshold r p μ := by linarith [P.threshold_large]
  have hδp : delta p μ ≤ p / 4 := by
    have hμsq : (4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg (μ - 2)]
    unfold delta
    apply (div_le_iff₀ (by positivity : 0 < μ ^ 2)).2
    have hh := mul_le_mul_of_nonneg_left hμsq (by positivity : 0 ≤ p / 4)
    linarith
  have hfloor : 0 < p - 3 * delta p μ / 4 := by linarith
  have hY' : (Real.exp (8192 * (r : ℝ) ^ 3 / μ ^ 2) / p) ^ t * (m : ℝ) ≤ (W.card : ℝ) := by
    norm_num at hY ⊢
    exact hY
  apply exists_book_of_resource_bounds χ hr t m P.time_large p (delta p μ) (threshold r p μ)
    hp.le P.delta_pos hcutoff hfloor W (fun _ => W) (fun _ => hW) hinitial
  intro S B A hcap
  have HB (i : Fin r) := A.bounds P.time_large hp.le P.delta_pos hcutoff hcap i
  have hc : coloursUsed S ≤ r * t := by
    unfold coloursUsed
    calc
      (∑ i, (S.spine i).card) ≤ ∑ _i : Fin r, t := sum_le_sum fun i _ => hcap i
      _ = _ := by simp
  have hB (i : Fin r) (b : ℝ) (hb : b ∈ B i) : threshold r p μ ≤ b := (A.threshold i b hb).le
  have hpos := reservoir_positive r t (coloursUsed S) p μ (W.card : ℝ) (S.reservoir.card : ℝ)
    B hr hp hpmax hbig ht hc hB (fun i => (HB i).2.2) hX A.reservoir
  refine ⟨card_pos.mp (by exact_mod_cast hpos), ?_⟩
  intro i
  exact_mod_cast pages_at_least_list r t (S.spine i).card p μ p (W.card : ℝ)
    ((S.pages i).card : ℝ) m (B i) hr hp hpmax hbig ht (hcap i) le_rfl (Nat.cast_nonneg m)
    (hB i) (HB i).2.2 hY' (A.pages i)

end MulticolourRamsey.BookFrame

end

section -- RamseyBookFrameConclusion


namespace MulticolourRamsey

theorem book_theorem_common (r : ℕ) (hr : 2 ≤ r) : CommonReservoirBookTheorem r :=
  fun n => BookFrame.common_reservoir_book n r (by omega)

theorem bound_from_book (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    (AppliedComb.Ramsey.hypergraphRamseyNumber 2 r (fun _ => k) : ℝ) ≤
      Real.exp (-((k : ℝ) / ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12))) * (r : ℝ) ^ (r * k) :=
  diagonal_of_common_reservoir_books r k hr hk (book_theorem_common r hr)

end MulticolourRamsey

end

namespace MulticolourRamsey
theorem _root_.solution (r : ℕ) (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
      (AppliedComb.Ramsey.hypergraphRamseyNumber 2 r (fun _ => k) : ℝ) ≤
        Real.exp (-δ * (k : ℝ)) * (r : ℝ) ^ (r * k) := MulticolourRamsey.eventual_of_explicit r hr (fun k hk => MulticolourRamsey.bound_from_book r k hr hk)

end MulticolourRamsey
