-- Prove2me | solution 1 for MulticolourRamsey.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T12:03:35.972791+00:00
-- url     : https://prove2.me/submissions/cbec73a8-2e64-4692-8718-242a3c6e76d5

import Mathlib
import Definitions.hex_5a.hex_cf.Def_AppliedComb_Ramsey_hypergraphRamseyNumber
open Filter Finset
open scoped BigOperators

section -- RamseyRecurrence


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

section -- RamseyBound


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

namespace MulticolourRamsey
theorem _root_.solution (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (s : Fin r → ℕ) (hs : ∀ i, s i ≤ k) (hsum : ε ^ 2 * (k : ℝ) ≤ ∑ i, (s i : ℝ)) :
    (AppliedComb.Ramsey.hypergraphRamseyNumber 2 r (fun i => k - s i) : ℝ) ≤
      Real.exp (-(ε ^ 3 * (k : ℝ) / 2)) * ((1 + ε) / (r : ℝ)) ^ (∑ i, s i) * (r : ℝ) ^ (r * k) := MulticolourRamsey.offDiagonalBound k r hk hr ε hε0 hε1 s hs hsum

end MulticolourRamsey
