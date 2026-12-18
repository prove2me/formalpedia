-- Prove2me | solution 1 for SelectionBiasReg.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:46:15.065755+00:00
-- url     : https://prove2.me/submissions/115ff652-e5b2-4ebb-ac1d-94e4f93b8a79

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_a8.hex_b3.Def_SelectionBiasReg_DNV

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

namespace S5G

lemma three_pt {A B C y1 y2 y3 : ℝ} (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (e1 : A * y1 ^ 2 + B * y1 + C = 0) (e2 : A * y2 ^ 2 + B * y2 + C = 0)
    (e3 : A * y3 ^ 2 + B * y3 + C = 0) : A = 0 ∧ B = 0 := by
  have h1 : A * (y1 + y2) + B = 0 := by
    have : (y1 - y2) * (A * (y1 + y2) + B) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h12
    · exact h
  have h2 : A * (y1 + y3) + B = 0 := by
    have : (y1 - y3) * (A * (y1 + y3) + B) = 0 := by linear_combination e1 - e3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h13
    · exact h
  have hA : A = 0 := by
    have : (y2 - y3) * A = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h23
    · exact h
  refine ⟨hA, ?_⟩
  rw [hA] at h1; linarith

lemma three_of_infinite {T : Set ℝ} (hT : T.Infinite) :
    ∃ y1 ∈ T, ∃ y2 ∈ T, ∃ y3 ∈ T, y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 := by
  obtain ⟨y1, h1⟩ := hT.nonempty
  obtain ⟨y2, h2, n2⟩ := hT.exists_notMem_finset {y1}
  obtain ⟨y3, h3, n3⟩ := hT.exists_notMem_finset {y1, y2}
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at n2 n3
  exact ⟨y1, h1, y2, h2, y3, h3, Ne.symm n2, fun h => n3.1 h.symm, fun h => n3.2 h.symm⟩

lemma log_gauss (a : ℝ) {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    Real.log (gaussianPDFReal 0 v (y - a)) =
      Real.log (Real.sqrt (2 * Real.pi * v))⁻¹ - (y - a) ^ 2 / (2 * v) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  rw [gaussianPDFReal_def]
  simp only
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Two Gaussian densities that agree on an infinite set have the same mean. -/
lemma gauss_eq_mean {a a' : ℝ} {v v' : NNReal} (hv : v ≠ 0) (hv' : v' ≠ 0) {T : Set ℝ}
    (hT : T.Infinite)
    (h : ∀ y ∈ T, gaussianPDFReal 0 v (y - a) = gaussianPDFReal 0 v' (y - a')) : a = a' := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hvpos' : (0 : ℝ) < v' := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv')
  set K := Real.log (Real.sqrt (2 * Real.pi * v))⁻¹ - Real.log (Real.sqrt (2 * Real.pi * v'))⁻¹
  have key : ∀ y ∈ T, ((v' : ℝ) - v) * y ^ 2 + (-2 * v' * a + 2 * v * a') * y +
      (v' * a ^ 2 - v * a' ^ 2 - 2 * v * v' * K) = 0 := by
    intro y hy
    have e := congrArg Real.log (h y hy)
    rw [log_gauss a hv, log_gauss a' hv'] at e
    have e2 : (y - a) ^ 2 / (2 * v) - (y - a') ^ 2 / (2 * v') = K := by
      simp only [K]; linarith
    field_simp at e2
    linear_combination e2
  obtain ⟨y1, h1, y2, h2, y3, h3, n12, n13, n23⟩ := three_of_infinite hT
  obtain ⟨hA, hB⟩ := three_pt n12 n13 n23 (key y1 h1) (key y2 h2) (key y3 h3)
  have hvv : (v' : ℝ) = v := by linarith
  rw [hvv] at hB
  have : (2 * (v : ℝ)) * (a' - a) = 0 := by linear_combination hB
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

lemma infinite_of_pos {T : Set ℝ} (h : 0 < volume T) : T.Infinite := by
  intro hf
  exact h.ne' (hf.measure_zero volume)

end S5G

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.S5G in
theorem solution :
    Condition1 (cartesian truncF truncS truncD truncQ) := by
  classical
  intro θ hθ θ' hθ' hD hpos hk
  obtain ⟨⟨w, hw⟩, ⟨S, hS, hs⟩, -, hq⟩ := hθ
  obtain ⟨⟨w', hw'⟩, ⟨S', hS', hs'⟩, -, hq'⟩ := hθ'
  have hq1 : θ.q = gaussDensity 1 := hq
  have hq1' : θ'.q = gaussDensity 1 := hq'
  set one : TruncX := ⟨1, by simp⟩ with hone_def
  have hsub : {x | θ.f x ≠ θ'.f x} ⊆ {one} := by
    rintro ⟨x, hx0⟩ hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0
    rcases hx0 with rfl | rfl
    · exfalso; apply hx; simp [hw, hw']
    · rfl
  obtain ⟨x1, hx1⟩ := nonempty_of_measure_ne_zero hpos.ne'
  have hx1one : x1 = one := hsub hx1
  have hne : θ.f one ≠ θ'.f one := by rw [← hx1one]; exact hx1
  have hone : 0 < θ.D {one} := lt_of_lt_of_le hpos (measure_mono hsub)
  have hae := Measure.ae_ae_of_ae_prod hk
  have h1 : ∀ᵐ y ∂volume, θ.kernel (one, y) = θ'.kernel (one, y) := by
    by_contra hc
    have : θ.D {one} = 0 := by
      rw [Filter.Eventually, mem_ae_iff] at hae
      apply measure_mono_null _ hae
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hc
    exact hone.ne' this
  set U := {y : ℝ | (((one : TruncX) : ℝ), y) ∈ S}
  have hU : 0 < volume U := (hS one).2.measure_pos volume (hS one).1
  set T := {y : ℝ | gaussianPDFReal 0 (Real.toNNReal (1 ^ 2)) (y - θ.f one) =
    gaussianPDFReal 0 (Real.toNNReal (1 ^ 2)) (y - θ'.f one)}
  have hv : Real.toNNReal (1 ^ 2) ≠ 0 := by simp
  have hUT : U ⊆ T ∪ {y | ¬ θ.kernel (one, y) = θ'.kernel (one, y)} := by
    intro y hy
    by_cases hg : θ.kernel (one, y) = θ'.kernel (one, y)
    · left
      simp only [Tuple.kernel, obsKernel, hs, hs', hq1, hq1', gaussDensity] at hg
      have hyS : (((one : TruncX) : ℝ), y) ∈ S := hy
      rw [if_pos hyS, one_mul] at hg
      by_cases hyS' : (((one : TruncX) : ℝ), y) ∈ S'
      · rw [if_pos hyS', one_mul] at hg; exact hg
      · rw [if_neg hyS', zero_mul] at hg
        exact absurd hg (gaussianPDFReal_pos _ _ _ hv).ne'
    · right; exact hg
  have hTpos : 0 < volume T := by
    by_contra hT0
    push Not at hT0
    have hT0' : volume T = 0 := le_antisymm hT0 bot_le
    have : volume U = 0 := by
      apply measure_mono_null hUT
      exact measure_union_null hT0' (by rw [Filter.Eventually, mem_ae_iff] at h1; exact h1)
    exact hU.ne' this
  exact hne (gauss_eq_mean hv hv (infinite_of_pos hTpos) (fun y hy => hy))
