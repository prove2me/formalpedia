-- Prove2me | solution 1 for SelectiveDisclosure.split_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:47:53.105897+00:00
-- url     : https://prove2.me/submissions/9e06d7cc-822a-4747-aa3e-061412db6886

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace SplitReal

variable {Θ : Type*} [Fintype Θ]

section Split

variable {K : ℕ} {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {w : Fin K → ℝ} {b : Fin K → Θ → ℝ}
  (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, b i ∈ stdSimplex ℝ Θ) (hs : ∀ θ, ∑ i, w i * b i θ = μ θ)

include hw hb in
theorem wb_nonneg (i : Fin K) (θ : Θ) : 0 ≤ w i * b i θ := mul_nonneg (hw i) ((hb i).1 θ)

include hw hb hs in
theorem wb_zero {θ : Θ} (h : μ θ = 0) (i : Fin K) : w i * b i θ = 0 := by
  have := hs θ
  rw [h] at this
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => wb_nonneg hw hb i θ)).1 this i
    (Finset.mem_univ i)

include hw hb hs in
theorem splitW_sum (θ : Θ) (hθ : 0 < μ θ) :
    ∑ i, ENNReal.ofReal (w i * b i θ / μ θ) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (wb_nonneg hw hb i θ) hθ.le),
    ← Finset.sum_div, hs θ, div_self hθ.ne', ENNReal.ofReal_one]

open Classical in
noncomputable def splitX : Experiment Θ := fun θ =>
  if hθ : 0 < μ θ then
    (PMF.ofFintype (fun i => ENNReal.ofReal (w i * b i θ / μ θ)) (splitW_sum hw hb hs θ hθ)).map
      (fun i : Fin K => (i : ℕ))
  else PMF.pure 0

theorem fin_val_inj : Function.Injective (fun i : Fin K => (i : ℕ)) := fun i j h => Fin.ext h

theorem map_inj_apply {X Y : Type*} {f : X → Y} (hf : Function.Injective f) (q : PMF X) (x : X) :
    (q.map f) (f x) = q x := by
  classical
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    rw [if_neg (hf.ne hy).symm]

include hμ in
theorem splitX_mul (θ : Θ) (i : Fin K) :
    μ θ * (splitX hw hb hs θ (i : ℕ)).toReal = w i * b i θ := by
  unfold splitX
  by_cases hθ : 0 < μ θ
  · rw [dif_pos hθ, map_inj_apply fin_val_inj, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (wb_nonneg hw hb i θ) hθ.le)]
    field_simp
  · have h0 : μ θ = 0 := le_antisymm (not_lt.1 hθ) (hμ.1 θ)
    rw [dif_neg hθ, h0, zero_mul, wb_zero hw hb hs h0 i]

include hμ in
theorem splitX_mul_out (θ : Θ) (s : ℕ) (hs' : K ≤ s) :
    μ θ * (splitX hw hb hs θ s).toReal = 0 := by
  classical
  unfold splitX
  by_cases hθ : 0 < μ θ
  · rw [dif_pos hθ, PMF.map_apply, ENNReal.tsum_eq_zero.2 (fun i => by
      rw [if_neg]; intro h; have := i.2; omega)]
    simp only [ENNReal.toReal_zero, mul_zero]
  · have h0 : μ θ = 0 := le_antisymm (not_lt.1 hθ) (hμ.1 θ)
    rw [dif_neg hθ, h0, zero_mul]

include hμ in
theorem probOut_splitX (i : Fin K) : ∑ θ, μ θ * (splitX hw hb hs θ (i : ℕ)).toReal = w i := by
  simp_rw [splitX_mul hμ hw hb hs]
  rw [← Finset.mul_sum, (hb i).2, mul_one]

include hμ in
theorem postOf_splitX (i : Fin K) (hi : w i ≠ 0) :
    postOf μ (splitX hw hb hs) (i : ℕ) = b i := by
  funext θ
  unfold postOf
  rw [splitX_mul hμ hw hb hs, probOut_splitX hμ hw hb hs]
  field_simp

end Split

end SplitReal

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ : Type*} [Fintype Θ] {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {K : ℕ}
    (w : Fin K → ℝ) (b : Fin K → Θ → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, b i ∈ stdSimplex ℝ Θ)
    (hs : ∀ θ, ∑ i, w i * b i θ = μ θ) :
    ∃ e : Experiment Θ, (∀ i : Fin K, ∑ θ, μ θ * (e θ i).toReal = w i) ∧
      (∀ i : Fin K, w i ≠ 0 → postOf μ e i = b i) ∧
      (∀ s : ℕ, K ≤ s → ∑ θ, μ θ * (e θ s).toReal = 0) :=
  ⟨SplitReal.splitX hw hb hs, SplitReal.probOut_splitX hμ hw hb hs,
    SplitReal.postOf_splitX hμ hw hb hs,
    fun s hs' => Finset.sum_eq_zero fun θ _ => SplitReal.splitX_mul_out hμ hw hb hs θ s hs'⟩
