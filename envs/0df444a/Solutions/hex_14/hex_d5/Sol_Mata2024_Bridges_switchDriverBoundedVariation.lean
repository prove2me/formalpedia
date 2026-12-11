-- Prove2me | solution 1 for Mata2024.Bridges.switchDriverBoundedVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:13:05.014015+00:00
-- url     : https://prove2.me/submissions/4f64f6a7-0ec8-4973-bd88-2e7b2495dcf1

import Theorems.hex_77.hex_3e.Thm_Mata2024_Bridges_canonicalMeasurablePathVariation
import Theorems.hex_19.hex_32.Thm_Noba2021_Bridges_actualBoundedVariation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (n : ℕ) (hBV : BV (S.single j)) :
    ∀ᵐ ω ∂S.Pmap i, LocallyBoundedVariationOn (S.driver (n,j) ω) univ := by
  let M := S.single j
  let N : Noba2021.Model (S.Psingle j) (S.Fsingle j) :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let f (ω : Ω) (t : ℝ≥0) := M.X t ω
  let g := S.driver (n,j)
  have hMap := hS
  obtain ⟨_,_,hP,_,hD,_,_,_,hc,hLaw,_,_,_⟩ := hMap
  letI : IsProbabilityMeasure (S.Psingle j) := (hP j).1
  have hb : ∀ᵐ ω ∂S.Psingle j, LocallyBoundedVariationOn (f ω) univ :=
    (Noba2021.Bridges.actualBoundedVariation (S.Psingle j) (S.Fsingle j) N).mp hBV
  have hf : Measurable f := measurable_pi_lambda _ (fun t =>
    (M.adapted t).mono ((S.Fsingle j).le t) le_rfl)
  have hh (m : ℕ) : ∀ᵐ ω ∂S.Pmap i, eVariationOn (g ω) (Icc 0 (m : ℝ≥0)) < ⊤ := by
    obtain ⟨V,hV,hC⟩ := Mata2024.Bridges.canonicalMeasurablePathVariation (m : ℝ≥0)
    have hMe : MeasurableSet {Y : ℝ≥0 → ℝ | V Y < ⊤} :=
      measurableSet_lt hV measurable_const
    have H₀ : ∀ᵐ ω ∂S.Psingle j, V (f ω) < ⊤ := by
      filter_upwards [hb,M.levy.cadlag_ae] with ω ho hcd
      rw [hC (f ω) (fun t => (hcd t).1)]
      exact lt_top_iff_ne_top.mpr (by simpa only [univ_inter,BoundedVariationOn] using ho 0 m (mem_univ _) (mem_univ _))
    have hG : ∀ᵐ Y ∂(S.Pmap i).map g, V Y < ⊤ := by
      rw [hLaw i n j]
      exact (ae_map_iff hf.aemeasurable hMe).mpr H₀
    filter_upwards [(ae_map_iff (hD n j).aemeasurable hMe).mp hG,hc i] with ω hFinite hCd
    rw [← hC (g ω) (fun t => ((hCd n j).2 t).1)]
    exact hFinite
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  intro s t _ _
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact ne_top_of_le_ne_top (hω m).ne (eVariationOn.mono _ (fun u hu => ⟨bot_le,hu.2.2.trans hm⟩))
