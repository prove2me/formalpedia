-- Prove2me | solution 1 for ResPCDegreeSize.Main.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:29:16.495588+00:00
-- url     : https://prove2.me/submissions/527ab969-86bd-4df5-a269-da96c96df45c

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Definitions.hex_38.hex_81.Def_ResPCDegreeSize_Main_ResolutionOverPolynomials
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
import Theorems.hex_e7.hex_a3.Thm_ResPCDegreeSize_Main_theorem_4_3
import Theorems.hex_4c.hex_12.Thm_ResPCDegreeSize_Main_proposition_5_1
import Theorems.hex_e9.hex_83.Thm_ResPCDegreeSize_Main_section_6_degree_le_n
import Theorems.hex_37.hex_2c.Thm_ResPCDegreeSize_Main_equations_55_56
import Theorems.hex_87.hex_14.Thm_ResPCDegreeSize_Main_fact_2_2
open MvPolynomial
open ResPCDegreeSize.Main

theorem solution {n p r D : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (F : CNF n) (hF : Unsatisfiable F)
    (hD : max (32 * (p - 1) ^ 2 * r) (8 * width F) ≤ D)
    (h1 : (1 : Poly n p) ∉ CD (encoding p F) D)
    (R : ResRefutation p F r) :
    (D : ℝ) / (32 * (p : ℝ) ^ 2 * r) * ((D : ℝ) / (16 * n)) ^ ((p - 1) * r) ≤
      Real.log (R.size : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨d, hd⟩ : ∃ d, d = (p - 1) * r := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = D / 4 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = D / (8 * (p - 1) * d) := ⟨_, rfl⟩
  have hDn : D ≤ n := ((section_6_degree_le_n (n := n) (p := p)).1 F hF).2 D h1
  obtain ⟨e1, e2, e3, -, -, -, -, -, e9⟩ :=
    equations_55_56 (p := p) (w := width F) hr hd hK ht hD hDn
  rw [← hd]
  have hd1 : 1 ≤ d := by
    rw [hd]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h8w : 8 * width F ≤ D := le_trans (le_max_right _ _) hD
  have h32 : 32 * (p - 1) ^ 2 * r ≤ D := le_trans (le_max_left _ _) hD
  have h4K : 4 * K ≤ D := by rw [hK]; omega
  have ht1 : 1 ≤ t := by
    have hpos : 0 < 8 * (p - 1) * d := by
      apply Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
    rw [ht, Nat.le_div_iff_mul_le hpos]
    have : 8 * (p - 1) * d ≤ 32 * (p - 1) ^ 2 * r := by
      rw [hd]
      have : 1 ≤ p - 1 := by omega
      calc 8 * (p - 1) * ((p - 1) * r) = 8 * ((p - 1) ^ 2 * r) := by ring
        _ ≤ 32 * ((p - 1) ^ 2 * r) := by omega
        _ = 32 * (p - 1) ^ 2 * r := by ring
    omega
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (p - 1) * d * t := ⟨_, rfl⟩
  rw [← hΔ] at e1
  -- the refutation is nonempty
  have hS : 1 ≤ R.size := by
    have h := R.ends_empty
    rcases hl : R.lines with _ | ⟨a, l⟩
    · rw [hl] at h; simp at h
    · simp [ResRefutation.size, hl]
  -- degree of the indicator polynomials
  have hdegind : ∀ h : Poly n p, h.totalDegree ≤ r → (ResPCDegreeSize.Main.indicator h).totalDegree ≤ d := by
    intro h hh
    unfold ResPCDegreeSize.Main.indicator
    refine le_trans (fact_2_2 (1 - h ^ (p - 1))).2.2.2.1 ?_
    refine le_trans (totalDegree_sub _ _) (max_le (by simp) ?_)
    refine le_trans (totalDegree_pow _ _) ?_
    rw [hd]; exact Nat.mul_le_mul_left _ hh
  have hline : ∀ ν : Fin R.size, ∀ h ∈ R.line ν, h.totalDegree ≤ r := by
    intro ν h hh
    have := (R.derivation ν.1 ν.2).1
    exact this h (by simpa [ResRefutation.line] using hh)
  -- families
  let m : Fin R.size → ℕ := fun ν => (R.line ν).card
  let g : ∀ ν : Fin R.size, Fin (m ν) → Poly n p :=
    fun ν i => ResPCDegreeSize.Main.indicator ((R.line ν).equivFin.symm i).1
  have hg : ∀ ν i, (g ν i).totalDegree ≤ d := fun ν i =>
    hdegind _ (hline ν _ ((R.line ν).equivFin.symm i).2)
  have hQ : boolAxioms n p ⊆ encoding p F := Set.subset_union_left
  obtain ⟨q, hq, -, hfex⟩ := theorem_4_3 (d := d) (K := K) (t := t) (encoding p F) hQ h1 ht1 (by omega) (by omega)
    (by rw [← hΔ]; omega) hS m g hg
  by_contra hlt
  push Not at hlt
  -- η bounds
  set η := eta p n K d with hη
  have hNpos : 0 < (Nn n K : ℝ) := by
    have : 1 ≤ Nn n K := by
      unfold Nn
      calc 1 = n.choose 0 := by simp
        _ ≤ ∑ j ∈ Finset.range (K + 1), n.choose j :=
          Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
            (by simp)
    exact_mod_cast this
  have hNle : (Nn n (K - d) : ℝ) ≤ Nn n K := by
    have : Nn n (K - d) ≤ Nn n K := by
      unfold Nn
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    exact_mod_cast this
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hη0 : 0 ≤ η := by
    rw [hη]; unfold eta
    apply mul_nonneg
    · have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · positivity
  have hη1 : η ≤ 1 := by
    rw [hη]; unfold eta
    have h1' : (Nn n (K - d) : ℝ) / Nn n K ≤ 1 := by rw [div_le_one hNpos]; exact hNle
    have h2' : 0 ≤ (Nn n (K - d) : ℝ) / Nn n K := by positivity
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    nlinarith
  -- log S < η t
  have hbound : (D : ℝ) / (32 * (p : ℝ) ^ 2 * r) * ((D : ℝ) / (16 * n)) ^ d ≤
      (D : ℝ) / (32 * p * d) * ((D : ℝ) / (16 * n)) ^ d := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_left (by positivity)
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      positivity
    · have : d ≤ p * r := by rw [hd]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have : (d : ℝ) ≤ p * r := by exact_mod_cast this
      have : (0 : ℝ) ≤ p := by linarith
      nlinarith
  have hlog : Real.log (R.size : ℝ) < η * t := by linarith
  have hSpos : (0 : ℝ) < R.size := by exact_mod_cast hS
  have hSlt : (R.size : ℝ) * (1 - η) ^ t < 1 := by
    have h1e : (1 - η) ^ t ≤ Real.exp (-(η * t)) := by
      calc (1 - η) ^ t ≤ (Real.exp (-η)) ^ t := by
            apply pow_le_pow_left₀ (by linarith)
            have := Real.add_one_le_exp (-η); linarith
        _ = Real.exp (-(η * t)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp : (R.size : ℝ) * Real.exp (-(η * t)) < 1 := by
      have : (R.size : ℝ) = Real.exp (Real.log R.size) := (Real.exp_log hSpos).symm
      rw [this, ← Real.exp_add]
      calc Real.exp (Real.log R.size + -(η * t)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    calc (R.size : ℝ) * (1 - η) ^ t ≤ (R.size : ℝ) * Real.exp (-(η * t)) :=
          mul_le_mul_of_nonneg_left h1e hSpos.le
      _ < 1 := hexp
  obtain ⟨f, hfV, -, hfnot, hfprod⟩ := hfex hSlt
  have hfdeg : f.totalDegree ≤ K := (mem_restrictTotalDegree _ _ _).mp hfV
  have hq' : ∀ ν j, q ν j ∈
      Submodule.span (ZMod p) (ResPCDegreeSize.Main.indicator '' (R.line ν : Set (Poly n p))) := by
    intro ν j
    refine Submodule.span_mono ?_ (hq ν j)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ((R.line ν).equivFin.symm i).2, rfl⟩
  have h43 : ∀ ν, ∀ h ∈ R.line ν,
      f * rsProduct (q ν) * ResPCDegreeSize.Main.indicator h ∈ CD (encoding p F) D := by
    intro ν h hh
    have := hfprod ν ((R.line ν).equivFin ⟨h, hh⟩)
    simp only [g, Equiv.symm_apply_apply] at this
    rw [mul_right_comm]; exact this
  have := (proposition_5_1 (Δ := Δ) (K := K) hr ht1 hd (by rw [hΔ]; ring) F R q hq' f hfdeg h43
    (by
      have : max (2 * Δ + 2 * d) (Δ + width F) ≤ 3 * K := by
        apply max_le <;> omega
      omega)).2
  exact hfnot this
