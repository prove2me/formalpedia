-- Prove2me | solution 1 for BoundedPrimeGap.bounded_prime_gap_70m
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:32:42.366815+00:00
-- url     : https://prove2.me/submissions/49bd5fe1-00e9-4e6a-98c4-54997cedf571
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Theorems.hex_ec.hex_1c.Thm_BoundedPrimeGap_zhang_dhl_3500000_2
import Theorems.hex_87.hex_23.Thm_BoundedPrimeGap_narrow_admissible_3500000

open BoundedPrimeGap

/--
Reduction of Zhang's Theorem 1 consequence (Annals 179, 2014, eq. (1.5)) to its two
mathematical ingredients.  Child 1 (`zhang_dhl_3500000_2`) is the analytic core: an
admissible 3.5*10^6-tuple has infinitely many translates containing at least two primes.
Child 2 (`narrow_admissible_3500000`) is the finite prime-counting fact that an admissible
3.5*10^6-tuple of diameter <= 7*10^7 exists.  Applying child 1 to the tuple of child 2,
two primes n+h_i < n+h_j in a translate differ by at most the tuple diameter, hence by at
most 7*10^7; the smaller one is >= n and n is unbounded, giving infinitely many such p.
-/
theorem solution :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 70000000}.Infinite := by
  obtain ⟨h, h_adm, h_diam⟩ := narrow_admissible_3500000
  have hmono : StrictMono h := h_adm.1
  have hInf : {n : ℕ | (Finset.univ.filter (fun i : Fin 3500000 => (n + h i).Prime)).card ≥ 2}.Infinite :=
    zhang_dhl_3500000_2 h h_adm
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hnmem, hNn⟩ := hInf.exists_gt N
  have hcard : 2 ≤ (Finset.univ.filter (fun i : Fin 3500000 => (n + h i).Prime)).card := by
    simpa using hnmem
  have hlt : 1 < (Finset.univ.filter (fun i : Fin 3500000 => (n + h i).Prime)).card := by
    omega
  rcases Finset.one_lt_card.mp hlt with ⟨i, hi, j, hj, hne⟩
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hpi : Nat.Prime (n + h i) := hi'.2
  have hpj : Nat.Prime (n + h j) := hj'.2
  have hhne : h i ≠ h j := fun heq => hne (hmono.injective heq)
  have hdiff_le_diameter : ∀ a b : Fin 3500000, h b - h a ≤ diameter h := by
    intro a b
    unfold diameter
    have hbdd : BddAbove (Set.range h) := (Set.finite_range h).bddAbove
    have hsb : h b ≤ sSup (Set.range h) := le_csSup hbdd ⟨b, rfl⟩
    have hinfa : sInf (Set.range h) ≤ h a :=
      csInf_le (bddBelow_def.mpr ⟨0, by intro x hx; exact Nat.zero_le x⟩) ⟨a, rfl⟩
    exact le_trans (Nat.sub_le_sub_right hsb (h a)) (Nat.sub_le_sub_left hinfa (sSup (Set.range h)))
  rcases lt_or_gt_of_ne hhne with hihj | hjhi
  · refine ⟨n + h i, ?_, ?_⟩
    · refine ⟨hpi, n + h j, hpj, Nat.add_lt_add_left hihj n, ?_⟩
      have hd := hdiff_le_diameter i j
      omega
    · omega
  · refine ⟨n + h j, ?_, ?_⟩
    · refine ⟨hpj, n + h i, hpi, Nat.add_lt_add_left hjhi n, ?_⟩
      have hd := hdiff_le_diameter j i
      omega
    · omega
