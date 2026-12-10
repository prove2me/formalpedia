-- Prove2me | solution 1 for MindUpload.PhaselessProbes.exactFiveProbeThreshold
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T05:39:37.430423+00:00
-- url     : https://prove2.me/submissions/afddd342-a499-4e5a-8b65-b497a7419d9a

import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

theorem solution :
    (∀ (u : Fin 5 → ℤ) (r : Fin 5 → ℤ), Function.Injective u →
      ∀ (a b c d : ℤ) (e f : Fin 5),
        (∀ i, i ≠ e → r i = |a+b*u i|) →
        (∀ i, i ≠ f → r i = |c+d*u i|) →
        (a = c ∧ b = d) ∨ (a = -c ∧ b = -d)) ∧
    (∀ u : Fin 4 → ℤ, Function.Injective u →
      ∃ (r : Fin 4 → ℤ) (a b c d : ℤ) (e f : Fin 4),
        (∀ i, i ≠ e → r i = |a+b*u i|) ∧
        (∀ i, i ≠ f → r i = |c+d*u i|) ∧
        ¬ ((a = c ∧ b = d) ∨ (a = -c ∧ b = -d))) := by
  constructor
  · intro u r hu a b c d e f hr1 hr2
    -- At least three indices differ from both e and f.
    set s := Finset.univ.filter (fun i : Fin 5 => i ≠ e ∧ i ≠ f) with hs
    have hsub : Finset.univ.filter (fun i : Fin 5 => ¬ (i ≠ e ∧ i ≠ f)) ⊆ {e, f} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases he : i = e
      · exact Or.inl he
      · have hf : i = f := by
          by_contra hf
          exact hi ⟨he, hf⟩
        exact Or.inr hf
    have hcard2 : ({e, f} : Finset (Fin 5)).card ≤ 2 := by
      calc ({e, f} : Finset (Fin 5)).card ≤ ({f} : Finset (Fin 5)).card + 1 :=
            Finset.card_insert_le e {f}
        _ = 2 := by simp
    have hle : (Finset.univ.filter (fun i : Fin 5 => ¬ (i ≠ e ∧ i ≠ f))).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) hcard2
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin 5 => i ≠ e ∧ i ≠ f)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hcard3 : 3 ≤ s.card := by
      have hseq : s.card = (Finset.univ.filter (fun i : Fin 5 => i ≠ e ∧ i ≠ f)).card := by
        rw [hs]
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    obtain ⟨j, hjmem⟩ := Finset.card_pos.mp (show 0 < (s.erase i).card by
      rw [Finset.card_erase_of_mem hi]; omega)
    obtain ⟨k, hkmem⟩ := Finset.card_pos.mp (show 0 < ((s.erase i).erase j).card by
      rw [Finset.card_erase_of_mem hjmem, Finset.card_erase_of_mem hi]; omega)
    rw [Finset.mem_erase] at hjmem hkmem
    obtain ⟨hji, hjs⟩ := hjmem
    obtain ⟨hkj, hk1⟩ := hkmem
    rw [Finset.mem_erase] at hk1
    obtain ⟨hki, hks⟩ := hk1
    have his : i ≠ e ∧ i ≠ f := by
      rw [hs] at hi
      simpa using (Finset.mem_filter.mp hi).2
    have hjs' : j ≠ e ∧ j ≠ f := by
      rw [hs] at hjs
      simpa using (Finset.mem_filter.mp hjs).2
    have hks' : k ≠ e ∧ k ≠ f := by
      rw [hs] at hks
      simpa using (Finset.mem_filter.mp hks).2
    -- Equal magnitudes give equal squares at good indices.
    have eq_of : ∀ t : Fin 5, t ≠ e → t ≠ f →
        (a ^ 2 - c ^ 2) + (2 * (a * b - c * d)) * u t + (b ^ 2 - d ^ 2) * (u t) ^ 2 = 0 := by
      intro t hte htf
      have h1 := hr1 t hte
      have h2 := hr2 t htf
      have habs : |a + b * u t| = |c + d * u t| := by rw [← h1, ← h2]
      have hsq : (a + b * u t) ^ 2 = (c + d * u t) ^ 2 := by
        have h := congrArg (fun x : ℤ => x ^ 2) habs
        simpa [sq_abs] using h
      linear_combination hsq
    have hEi := eq_of i his.1 his.2
    have hEj := eq_of j hjs'.1 hjs'.2
    have hEk := eq_of k hks'.1 hks'.2
    have huij : u i ≠ u j := by
      intro hh; exact hji (hu hh).symm
    have huik : u i ≠ u k := by
      intro hh; exact hki (hu hh).symm
    have hujk : u j ≠ u k := by
      intro hh; exact hkj (hu hh).symm
    -- Subtract pairs of equations and factor the differences.
    have hxy : (2 * (a * b - c * d)) + (b ^ 2 - d ^ 2) * (u i + u j) = 0 := by
      have hfact : (u j - u i) * ((2 * (a * b - c * d)) + (b ^ 2 - d ^ 2) * (u i + u j)) = 0 := by
        linear_combination hEj - hEi
      rcases mul_eq_zero.mp hfact with h | h
      · exact False.elim (huij (by omega : u i = u j))
      · exact h
    have hxz : (2 * (a * b - c * d)) + (b ^ 2 - d ^ 2) * (u i + u k) = 0 := by
      have hfact : (u k - u i) * ((2 * (a * b - c * d)) + (b ^ 2 - d ^ 2) * (u i + u k)) = 0 := by
        linear_combination hEk - hEi
      rcases mul_eq_zero.mp hfact with h | h
      · exact False.elim (huik (by omega : u i = u k))
      · exact h
    have hC : b ^ 2 - d ^ 2 = 0 := by
      have hfact : (b ^ 2 - d ^ 2) * (u j - u k) = 0 := by
        linear_combination hxy - hxz
      rcases mul_eq_zero.mp hfact with h | h
      · exact h
      · exact False.elim (hujk (by omega : u j = u k))
    have hB : 2 * (a * b - c * d) = 0 := by
      simp [hC] at hxy
      omega
    have hA : a ^ 2 - c ^ 2 = 0 := by
      simp [hB, hC] at hEi
      exact hEi
    have ha_sq : a ^ 2 = c ^ 2 := by linarith
    have hb_sq : b ^ 2 = d ^ 2 := by linarith
    have hab_eq : a * b = c * d := by omega
    have ha_or : a = c ∨ a = -c := by
      have hfact : (a - c) * (a + c) = 0 := by linear_combination ha_sq
      rcases mul_eq_zero.mp hfact with h | h
      · left; linarith
      · right; linarith
    have hb_or : b = d ∨ b = -d := by
      have hfact : (b - d) * (b + d) = 0 := by linear_combination hb_sq
      rcases mul_eq_zero.mp hfact with h | h
      · left; linarith
      · right; linarith
    rcases ha_or with hac | hac <;> rcases hb_or with hbd | hbd
    · exact Or.inl ⟨hac, hbd⟩
    · -- a = c, b = -d : then a * b = 0, so one factor vanishes.
      have hd_eq : d = -b := by linarith
      have hab2 : a * b = a * (-b) := by
        have h := hab_eq
        rw [← hac, hd_eq] at h
        exact h
      have hz : 2 * (a * b) = 0 := by linear_combination hab2
      have hab0 : a * b = 0 := by omega
      rcases mul_eq_zero.mp hab0 with ha0 | hb0
      · exact Or.inr ⟨by omega, hbd⟩
      · exact Or.inl ⟨hac, by omega⟩
    · -- a = -c, b = d : then a * b = 0, so one factor vanishes.
      have hc_eq : c = -a := by linarith
      have hab2 : a * b = (-a) * b := by
        have h := hab_eq
        rw [hc_eq, ← hbd] at h
        exact h
      have hz : 2 * (a * b) = 0 := by linear_combination hab2
      have hab0 : a * b = 0 := by omega
      rcases mul_eq_zero.mp hab0 with ha0 | hb0
      · exact Or.inl ⟨by omega, hbd⟩
      · exact Or.inr ⟨hac, by omega⟩
    · exact Or.inr ⟨hac, hbd⟩
  · intro u _hu
    refine ⟨fun i => if i = 0 then |(u 2 - 2 * u 3) + 1 * u i|
        else |(-(u 2) - 2 * u 3) + 3 * u i|,
      -(u 2) - 2 * u 3, 3, u 2 - 2 * u 3, 1, 0, 1, ?_, ?_, ?_⟩
    · intro i hi
      show (if i = 0 then |(u 2 - 2 * u 3) + 1 * u i|
        else |(-(u 2) - 2 * u 3) + 3 * u i|) = _
      rw [if_neg hi]
    · intro i hi
      by_cases h0 : i = 0
      · subst h0
        show (if (0 : Fin 4) = 0 then |(u 2 - 2 * u 3) + 1 * u 0|
          else |(-(u 2) - 2 * u 3) + 3 * u 0|) = _
        rw [if_pos rfl]
      by_cases h2 : i = 2
      · subst h2
        have hne : (2 : Fin 4) ≠ 0 := by decide
        show (if (2 : Fin 4) = 0 then |(u 2 - 2 * u 3) + 1 * u 2|
          else |(-(u 2) - 2 * u 3) + 3 * u 2|) = _
        rw [if_neg hne]
        congr 1
        ring
      by_cases h3 : i = 3
      · subst h3
        have hne : (3 : Fin 4) ≠ 0 := by decide
        show (if (3 : Fin 4) = 0 then |(u 2 - 2 * u 3) + 1 * u 3|
          else |(-(u 2) - 2 * u 3) + 3 * u 3|) = _
        rw [if_neg hne]
        have hneg : (-(u 2) - 2 * u 3) + 3 * u 3 = -((u 2 - 2 * u 3) + 1 * u 3) := by ring
        rw [hneg, abs_neg]
      · exfalso
        fin_cases i
        · exact h0 rfl
        · exact hi rfl
        · exact h2 rfl
        · exact h3 rfl
    · rintro (⟨-, hb⟩ | ⟨-, hb⟩) <;> omega
