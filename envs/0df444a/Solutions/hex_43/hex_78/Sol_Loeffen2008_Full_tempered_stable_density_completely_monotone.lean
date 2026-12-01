-- Prove2me | solution 1 for Loeffen2008.Full.tempered_stable_density_completely_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:36:52.792785+00:00
-- url     : https://prove2.me/submissions/831fa91b-04d3-448b-b4f9-892010924b5f

import Theorems.hex_d9.hex_eb.Thm_Loeffen2008_Full_nonpositive_power_density_completely_monotone
import Theorems.hex_5b.hex_e1.Thm_Loeffen2008_Full_negative_exponential_completely_monotone
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open scoped Topology BigOperators
noncomputable section

theorem solution (l α β : ℝ) (hl : 0 < l) (hβ : 0 < β)
    (hα : -1 ≤ α) (hα2 : α < 2) :
    ContDiffOn ℝ ⊤
      (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n
        (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) x := by
  let f : ℝ → ℝ := fun x => l * Real.rpow x (-1-α)
  let g : ℝ → ℝ := fun x => Real.exp (-β*x)
  have hp : -1-α ≤ 0 := by linarith
  have hf : ContDiffOn ℝ ⊤ f (Ioi 0) :=
    (Loeffen2008.Full.nonpositive_power_density_completely_monotone
      l (-1-α) hl hp).1
  have hg : ContDiffOn ℝ ⊤ g (Ioi 0) :=
    (Loeffen2008.Full.negative_exponential_completely_monotone β hβ).1
  have hcont : ContDiffOn ℝ ⊤
      (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) := by
    simpa [f, g] using hf.mul hg
  constructor
  · exact hcont
  · intro n x hx
    have hcontFinite : ContDiffWithinAt ℝ n
        (fun z : ℝ => f z * g z) (Ioi 0) x := by
      simpa [f, g] using (hcont x hx).of_le (by simp)
    have hcontAt : ContDiffAt ℝ n (fun z : ℝ => f z * g z) x :=
      hcontFinite.contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hcontAt hx
    have hfSign : ∀ i : ℕ, 0 ≤ (-1 : ℝ)^i * iteratedDeriv i f x := by
      intro i
      have hfi : ContDiffAt ℝ i f x :=
        (hf x hx).of_le (by simp) |>.contDiffAt (isOpen_Ioi.mem_nhds hx)
      have hfw := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Ioi (0 : ℝ)) hfi hx
      have h := (Loeffen2008.Full.nonpositive_power_density_completely_monotone
        l (-1-α) hl hp).2 i x hx
      rw [hfw] at h
      simpa [f] using h
    have hgSign : ∀ j : ℕ, 0 ≤ (-1 : ℝ)^j * iteratedDeriv j g x := by
      intro j
      have hgj : ContDiffAt ℝ j g x :=
        (hg x hx).of_le (by simp) |>.contDiffAt (isOpen_Ioi.mem_nhds hx)
      have hgw := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Ioi (0 : ℝ)) hgj hx
      have h := (Loeffen2008.Full.negative_exponential_completely_monotone
        β hβ).2 j x hx
      rw [hgw] at h
      simpa [g] using h
    have hleib :
        iteratedDeriv n (fun z : ℝ => f z * g z) x =
          ∑ i ∈ Finset.range (n+1),
            (n.choose i : ℝ) * iteratedDeriv i f x *
              iteratedDeriv (n-i) g x := by
      exact iteratedDeriv_mul
        ((hf x hx).of_le (by simp) |>.contDiffAt (isOpen_Ioi.mem_nhds hx))
        ((hg x hx).of_le (by simp) |>.contDiffAt (isOpen_Ioi.mem_nhds hx))
    have hsum : 0 ≤
        ∑ i ∈ Finset.range (n+1),
          (-1 : ℝ)^n *
            ((n.choose i : ℝ) * iteratedDeriv i f x *
              iteratedDeriv (n-i) g x) := by
      apply Finset.sum_nonneg
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpi := hfSign i
      have hgj := hgSign (n-i)
      have hchoose : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
      have hterm : 0 ≤
          ((-1 : ℝ)^i * iteratedDeriv i f x) *
          ((-1 : ℝ)^(n-i) * iteratedDeriv (n-i) g x) :=
        mul_nonneg hpi hgj
      have hpow : (-1 : ℝ)^n = (-1 : ℝ)^i * (-1 : ℝ)^(n-i) := by
        rw [← pow_add]
        congr 1
        omega
      have hsignprod : 0 ≤ (-1 : ℝ)^n *
          (iteratedDeriv i f x * iteratedDeriv (n-i) g x) := by
        rw [hpow]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
      have hweighted := mul_nonneg hchoose hsignprod
      simpa [mul_assoc, mul_left_comm, mul_comm] using hweighted
    rw [hwithin, hleib, Finset.mul_sum]
    exact hsum
