-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.verificationOfFiniteBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:54:18.797836+00:00
-- url     : https://prove2.me/submissions/6dcd49ba-15f4-4330-b7a5-1bafc23f87e8

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (f : ℝ → ℝ) (D : ℝ → ℝ≥0 → Ω → ℝ)
    (hD : RealisesValue L p q f D)
    (hclock : ∀ x D', IsParisianPolicy L x D' →
      clockPolicyValue L p q x D' = occupationPolicyValue L p q x D')
    (hfinite : ∀ (x : ℝ) (D' : ℝ≥0 → Ω → ℝ), IsParisianPolicy L x D' →
      let h (n : ℕ) (ω : Ω) :=
        ∫⁻ t in Icc (0 : ℝ) (n : ℝ),
          ENNReal.ofReal (Real.exp (-q*t-p*
            (negativeOccupation (riskProcess L x D') t.toNNReal ω).toReal))
          ∂dividendMeasure D' ω
      (∀ n, AEMeasurable (h n) P) ∧ (∀ n, (∫⁻ ω, h n ω ∂P) ≤ ENNReal.ofReal (f x))) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by
  intro x
  have hall (D' : ℝ≥0 → Ω → ℝ) (hD' : IsParisianPolicy L x D') :
      clockPolicyValue L p q x D' ≤ ENNReal.ofReal (f x) := by
    let w (ω : Ω) (t : ℝ) :=
      ENNReal.ofReal (Real.exp (-q*t-p*
        (negativeOccupation (riskProcess L x D') t.toNNReal ω).toReal))
    let h (n : ℕ) (ω : Ω) :=
      ∫⁻ t in Icc (0 : ℝ) (n : ℝ), w ω t ∂dividendMeasure D' ω
    have hUnion : (⋃ n : ℕ, Icc (0 : ℝ) (n : ℝ)) = Ici 0 := by
      ext t
      simp only [mem_iUnion, mem_Icc, mem_Ici]
      constructor
      · rintro ⟨_, ht, _⟩
        exact ht
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact ⟨n, ht, hn⟩
    have hSet : Monotone (fun n : ℕ => Icc (0 : ℝ) (n : ℝ)) :=
      fun _ _ hab => Icc_subset_Icc_right (Nat.cast_le.mpr hab)
    have hmono : Monotone h := by
      intro a b hab ω
      exact lintegral_mono' (Measure.restrict_mono (hSet hab) le_rfl) le_rfl
    have he (ω : Ω) :
        (∫⁻ t in Ici (0 : ℝ), w ω t ∂dividendMeasure D' ω) = ⨆ n, h n ω := by
      rw [← hUnion, setLIntegral_iUnion_of_directed _ hSet.directed_le]
    obtain ⟨hm, hbound⟩ := hfinite x D' hD'
    rw [hclock x D' hD']
    unfold occupationPolicyValue
    change (∫⁻ ω, ∫⁻ t in Ici (0 : ℝ), w ω t ∂dividendMeasure D' ω ∂P) ≤ _
    simp only [he]
    rw [lintegral_iSup' (f := h) hm (Eventually.of_forall (fun ω a b hab => hmono hab ω))]
    exact iSup_le hbound
  apply le_antisymm
  · exact le_iSup_of_le (D x) (le_iSup_of_le (hD.2 x).1 le_rfl)
  · rw [(hD.2 x).2]
    exact iSup_le (fun D' => iSup_le (hall D'))
