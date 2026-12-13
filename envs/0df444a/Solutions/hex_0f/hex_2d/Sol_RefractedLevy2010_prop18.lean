-- Prove2me | solution 1 for RefractedLevy2010.prop18
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:11:46.718206+00:00
-- url     : https://prove2.me/submissions/c783fabb-29c0-442a-aec6-bebd71eef8f7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_31.hex_17.Thm_RefractedLevy2010_Bridges_bvBandBoundaryCases
import Theorems.hex_28.hex_c5.Thm_RefractedLevy2010_Bridges_bvBandPositiveInterior
import Theorems.hex_ef.hex_a1.Thm_RefractedLevy2010_Bridges_bandDensityDiscountConvergence
import Theorems.hex_f3.hex_87.Thm_RefractedLevy2010_Bridges_compactOccupationDensityLimit
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape
import Theorems.hex_97.hex_66.Thm_RefractedLevy2010_Bridges_occupationDiscountLimit
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x) := by
  classical
  have hPos (s : ℝ) (hs : 0 < s) (W' V' : ℝ → ℝ)
      (hW' : IsScaleFunction X s W') (hV' : IsScale (fun θ => X.ψ θ-δ*θ) s V') :
      HasDensity P U s (fun ω => min (lower U 0 ω) (upper U a ω))
        (bandDensity W' V' δ b a x) := by
    by_cases h : b = 0 ∨ b = a
    · exact Bridges.bvBandBoundaryCases X hcomplete δ b s a x hδ hBV hs.le ha hx hxa
        ⟨hb,hba⟩ h W' V' hW' hV' U hU
    · have hb' : 0 < b := lt_of_le_of_ne hb (fun e => h (Or.inl e.symm))
      have hab : b < a := lt_of_le_of_ne hba (fun e => h (Or.inr e))
      exact Bridges.bvBandPositiveInterior X hcomplete δ b s a x hδ hBV hs hb' hab hx hxa W' V' hW' hV' U hU
  by_cases hq' : 0 < q
  · exact hPos q hq' W V hW hV
  have hq0 : q = 0 := le_antisymm (le_of_not_gt hq') hq
  subst q
  let qn (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hqn (n : ℕ) : 0 < qn n := by dsimp only [qn]; positivity
  have hqn' (n : ℕ) : 0 ≤ qn n ∧ qn n ≤ 1 :=
    ⟨(hqn n).le,(div_le_one (by positivity : 0 < (n : ℝ)+1)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hAnti : Antitone qn := by
    intro i j hij
    have hc : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ)+1) (add_le_add_left hc 1)
  have hLim : Tendsto qn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Wn Vn pn rn hWn hVn hpn hrn hroot using
    (fun n => RefractedLevy2010.scalePair X δ hδ (qn n) (hqn n).le)
  have hD (n : ℕ) : HasDensity P U (qn n) (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity (Wn n) (Vn n) δ b a x) := hPos _ (hqn n) _ _ (hWn n) (hVn n)
  obtain ⟨hPt,hBd⟩ := Bridges.bandDensityDiscountConvergence X δ b a x 0 1 hδ hBV
    le_rfl zero_le_one ha hb hba hx hxa qn hqn' hLim W V hW hV Wn Vn hWn hVn
  have hXN : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => (hδ.1.trans (hδ.2 hBV)).not_ge h.2
  have hKT (t : ℝ) (ht : 0 ≤ t) (hta : t ≤ a) := (Bridges.refractedKernelBandShape X hXN 0 δ b t a
    le_rfl hδ.1.le hb ht hta W V hW hV).1
  have hfm : Measurable (bandDensity W V δ b a x) :=
    (((hKT a ha.le le_rfl).const_mul _).sub (hKT x hx hxa)).ite measurableSet_Icc measurable_const
  have hTs : IsStoppingTime 𝓕 (fun ω => min (lower U 0 ω) (upper U a ω)) :=
    ((Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2).min
      ((Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1)
  have hT := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  exact Bridges.compactOccupationDensityLimit P U _ 0 qn
    (fun n => bandDensity (Wn n) (Vn n) δ b a x) (bandDensity W V δ b a x)
    (Icc 0 a) measurableSet_Icc measure_Icc_lt_top hD hfm
    (fun y hy => ⟨if_neg hy,fun _ => if_neg hy⟩) hPt hBd
    (fun B hB => Bridges.occupationDiscountLimit P U hU.2.1.1 _ hT B hB 0 qn hAnti hLim)
