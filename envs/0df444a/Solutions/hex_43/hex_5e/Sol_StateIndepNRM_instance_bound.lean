-- Prove2me | solution 1 for StateIndepNRM.instance_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:44:04.400096+00:00
-- url     : https://prove2.me/submissions/9b057a80-38af-41ae-99e3-aa4687932a61

import Mathlib
import Definitions.hex_99.hex_ea.Def_StateIndepNRM_mtsPolicy
import Theorems.hex_64.hex_54.Thm_StateIndepNRM_eq_4
import Theorems.hex_35.hex_db.Thm_StateIndepNRM_eq_7
import Theorems.hex_3f.hex_49.Thm_StateIndepNRM_eq_8
import Theorems.hex_02.hex_3d.Thm_StateIndepNRM_lemma_1

open MeasureTheory Set StateIndepNRM

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l)
    (lo : Fin N → ℝ) (hlo : ∀ n, 0 < lo n)
    (hlol : ∀ n, ∀ t ∈ Icc 0 I.T, lo n ≤ l t n)
    (rBar : ℝ) (hrBar : 0 < rBar)
    (hrl : ∀ t ∈ Icc 0 I.T, I.revRate t (l t) ≤ rBar)
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) I.T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (hX : IsPoissonDemand I.T l 𝓕 X P) :
    optimalRevenue I - mtsRevenue I l P 𝓕 X ≤
      rBar * ∑ n, (Real.sqrt (Real.pi * fluidStock I.T l n) / (Real.sqrt 2 * lo n) + 1 / lo n) := by
  have h4 := StateIndepNRM.eq_4 I l hl P 𝓕 X hX
  have h7 := StateIndepNRM.eq_7 I l hl rBar hrBar hrl P 𝓕 X hX
  have h8 := StateIndepNRM.eq_8 I l hl P 𝓕 X hX
  have hsum :
      ∑ n, ∫ ω, max (I.T - productStockoutTime I.T l n X ω) 0 ∂P ≤
        ∑ n, (Real.sqrt (Real.pi * fluidStock I.T l n) / (Real.sqrt 2 * lo n) + 1 / lo n) :=
    Finset.sum_le_sum fun n _ => StateIndepNRM.lemma_1 I l hl lo hlo hlol P 𝓕 X hX n
  calc optimalRevenue I - mtsRevenue I l P 𝓕 X
      ≤ mtsDelta I l P X := h4
    _ = ∫ ω, (∫ t in stockoutTime I.T l X ω..I.T, I.revRate t (l t)) ∂P := h7.1
    _ ≤ rBar * ∫ ω, max (I.T - stockoutTime I.T l X ω) 0 ∂P := h7.2
    _ ≤ rBar * ∑ n, ∫ ω, max (I.T - productStockoutTime I.T l n X ω) 0 ∂P :=
        mul_le_mul_of_nonneg_left h8 hrBar.le
    _ ≤ rBar * ∑ n, (Real.sqrt (Real.pi * fluidStock I.T l n) / (Real.sqrt 2 * lo n) + 1 / lo n) :=
        mul_le_mul_of_nonneg_left hsum hrBar.le
