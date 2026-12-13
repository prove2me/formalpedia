-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvRefractedLowerMark
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:46:40.413465+00:00
-- url     : https://prove2.me/submissions/57a2fe58-b3fe-4932-8002-2f3d53bfa9cb

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_e7.hex_48.Thm_RefractedLevy2010_Bridges_bvRefractionAboveThreshold
import Theorems.hex_a0.hex_9d.Thm_RefractedLevy2010_Bridges_passageComparisonUntilLower
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary
import Theorems.hex_65.hex_d2.Thm_RefractedLevy2010_appendix23
import Theorems.hex_96.hex_52.Thm_RefractedLevy2010_theorem16

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hbx : b ≤ x) (hxa : x ≤ a) (hba : b < a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    (∫ ω, if lower U b ω < upper U a ω then
      Real.exp (-q*(lower U b ω).toReal)*W (U (lower U b ω).toNNReal ω) else 0 ∂P) =
      w W V δ b x 0 - V (x-b)/V (a-b)*w W V δ b a 0 := by
  obtain ⟨Y,hY,hσ,hν,hψ,hd⟩ := Bridges.subtractDeterministicDrift X δ
  let H := upper U a
  let T := lower U b
  let Z : ℝ≥0 → Ω → ℝ := fun s ω => x+X.X s ω-δ*(s : ℝ)
  let L' := lower Z b
  let H' := upper Z a
  let R := baseProcess Y (x-b)
  have hRV (s : ℝ≥0) (ω : Ω) : R s ω = Z s ω-b := by simp [R,Z,baseProcess,hY]; ring
  have hT' : lower R 0 = L' := by
    funext ω
    simp only [L',lower,hRV,sub_neg]
  have hH' : upper R (a-b) = H' := by
    funext ω
    simp only [H',upper,hRV,sub_lt_sub_iff_right]
  have hYBV : Y.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using hBV
  have hYpos : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    rw [hd] at H
    exact (sub_pos.mpr (hδ.2 hBV)).not_ge H.2
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ hqθ
    rw [hψ] at hqθ ⊢
    simpa only [neg_mul] using hV.2.2.2.2 θ hθ hqθ
  let f (y : ℝ) := if y ≤ 0 then W (b+y) else 0
  have hWm : Measurable W := by
    have hM := hW.2.2.1.measurable_piecewise continuousOn_const measurableSet_Ici
      (f := W) (g := fun _ : ℝ => (0 : ℝ))
    have hEq : (Ici (0 : ℝ)).piecewise W (fun _ => 0) = W := by
      funext s
      by_cases hs : 0 ≤ s
      · simp [hs]
      · simp [hs,hW.1 s (lt_of_not_ge hs)]
    rwa [hEq] at hM
  have hWn (s : ℝ) : 0 ≤ W s := by
    by_cases hs : 0 ≤ s
    · exact hW.2.1 s hs
    · rw [hW.1 s (lt_of_not_ge hs)]
  have hfn (s : ℝ) : 0 ≤ f s := by dsimp [f]; split <;> first | exact hWn _ | exact le_rfl
  have hfm : Measurable f := (hWm.comp (measurable_const.add measurable_id)).ite
    measurableSet_Iic measurable_const
  have hfB (s : ℝ) : f s ≤ W b := by
    by_cases hs : s ≤ 0
    · rw [show f s = W (b+s) from if_pos hs]
      by_cases ht : 0 ≤ b+s
      · exact hW.2.2.2.1 (mem_Ici.mpr ht) (mem_Ici.mpr hb) (by linarith)
      · rw [hW.1 _ (lt_of_not_ge ht)]; exact hWn b
    · rw [show f s = 0 from if_neg hs]; exact hWn b
  have hMark := (appendix23 Y hcomplete hYpos q hq V hVY (a-b) (sub_pos.mpr hba)).2.2
    (x-b) ⟨sub_nonneg.mpr hbx,sub_le_sub_right hxa b⟩ f (fun _ => 1) hfm measurable_const
    (fun s => ⟨hfn s,zero_le_one⟩) ⟨max (W b) 1,fun s =>
      ⟨(hfB s).trans (le_max_left _ _),le_max_right _ _⟩⟩ (Or.inl hYBV)
  dsimp only at hMark
  simp only [mul_one] at hMark
  have heX : (∫ ω, if T ω < H ω then
      Real.exp (-q*(T ω).toReal)*W (U (T ω).toNNReal ω) else 0 ∂P) =
    ∫ ω, if lower R 0 ω < upper R (a-b) ω then
      Real.exp (-q*(lower R 0 ω).toReal)*f (R (lower R 0 ω).toNNReal ω) else 0 ∂P := by
    rw [hT',hH']
    apply integral_congr_ae
    filter_upwards [hU.2.2,Bridges.bvRefractionAboveThreshold X δ b x hδ hBV U hU] with ω hu hh
    obtain ⟨hT,hs,_⟩ := Bridges.passageComparisonUntilLower U Z ω a b hh.2.1 hh.2.2
    change T ω = L' ω at hT
    change (H ω < T ω ↔ H' ω < L' ω) at hs
    have hU0 : U 0 ω = x := by simpa [X.X_zero] using hu 0
    have hZ0 : Z 0 ω = x := by simp [Z,X.X_zero]
    have hZr (t : ℝ≥0) : ContinuousWithinAt (fun s => Z s ω) (Ici t) t := by
      exact ((continuousWithinAt_const.add (X.rightCont ω t))).sub
        ((continuous_const.mul NNReal.continuous_coe).continuousWithinAt)
    have htU : T ω = H ω → T ω = ⊤ := fun ht => ht.trans
      (Bridges.distinctPassageNoFiniteTie U ω (hU.2.1.2.1 ω) a b
        (hU0 ▸ hbx) (hU0 ▸ hxa) hba ht)
    have htZ : L' ω = H' ω → L' ω = ⊤ := fun ht => ht.trans
      (Bridges.distinctPassageNoFiniteTie Z ω hZr a b
        (hZ0 ▸ hbx) (hZ0 ▸ hxa) hba ht)
    have hEq : T ω < H ω ↔ L' ω < H' ω := by
      constructor
      · intro H
        rcases lt_trichotomy (L' ω) (H' ω) with h|h|h
        · exact h
        · exact False.elim ((H.trans_le le_top).ne (hT.trans (htZ h)))
        · exact False.elim (H.not_ge (hs.mpr h).le)
      · intro hhZ
        rcases lt_trichotomy (T ω) (H ω) with h|h|h
        · exact h
        · exact False.elim ((hhZ.trans_le le_top).ne (hT.symm.trans (htU h)))
        · exact False.elim (hhZ.not_ge (hs.mp h).le)
    by_cases h : T ω < H ω
    · have hf := (h.trans_le le_top).ne
      have hco : (((T ω).toNNReal : ℝ≥0) : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal hf
      have hz : U (T ω).toNNReal ω = Z (T ω).toNNReal ω := hh.2.2 (T ω).toNNReal hco.le
      have hneg : R (T ω).toNNReal ω ≤ 0 := (Bridges.finiteRuinAtBoundary R ω
        (fun t => continuousWithinAt_const.add (Y.rightCont ω t)) (by simp [R,baseProcess,Y.X_zero,sub_nonneg.mpr hbx])
        (T ω).toNNReal (by rw [hT',← hT,hco])).1
      rw [if_pos h,if_pos (hEq.mp h),← hT,show f (R (T ω).toNNReal ω) =
        W (b+R (T ω).toNNReal ω) from if_pos hneg,hRV,← hz]
      congr 2 <;> ring
    · rw [if_neg h,if_neg (fun hv => h (hEq.mpr hv))]
  change (∫ ω, if T ω < H ω then Real.exp (-q*(T ω).toReal)*W (U (T ω).toNNReal ω) else 0 ∂P) = _
  rw [heX,hMark, hν, setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)).symm]
  have hConv := theorem16 X δ hδ hBV q hq W V hW hV b x a hb hbx hxa
  let J (s : ℝ) := ∫ y in Iio (-s), W (s+y+b) ∂X.ν
  let k (s : ℝ) := J s*(V (a-b-s)/V (a-b)*V (x-b)-V (x-b-s))
  have hIoc : (∫ s in Ioi (0 : ℝ), k s) = ∫ s in Ioc (0 : ℝ) (a-b), k s := by
    rw [← show Iic (a-b) ∩ Ioi (0 : ℝ) = Ioc 0 (a-b) by rw [inter_comm]; rfl,
      ← Measure.restrict_restrict measurableSet_Iic,← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s _ => ?_)
    by_cases hs : s ≤ a-b
    · exact (indicator_of_mem (show s ∈ Iic (a-b) from hs) k).symm
    · rw [indicator_of_notMem (show s ∉ Iic (a-b) from hs)]
      change k s = 0
      have ha' : a-b-s < 0 := by linarith [lt_of_not_ge hs]
      have hx' : x-b-s < 0 := by linarith [lt_of_not_ge hs]
      simp [k,hV.1 _ ha',hV.1 _ hx']
  have hEq : (∫ s in Ioc (0 : ℝ) (a-b), (∫ y in Iio (-s), f (s+y) ∂X.ν) *
      baseDensity V (a-b) (x-b) s) = ∫ s in Ioc (0 : ℝ) (a-b), k s := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hJ : (∫ y in Iio (-s), f (s+y) ∂X.ν) = J s := by
      apply setIntegral_congr_fun measurableSet_Iio
      intro y hy
      change f (s+y) = W (s+y+b)
      rw [show f (s+y) = W (b+(s+y)) from if_pos (by linarith [mem_Iio.mp hy]),add_comm b (s+y)]
    change (∫ y in Iio (-s), f (s+y) ∂X.ν) * baseDensity V (a-b) (x-b) s = k s
    rw [hJ]
    simp only [baseDensity,if_pos (show 0 ≤ s ∧ s ≤ a-b from ⟨hs.1.le,hs.2⟩),k]
    ring
  rw [hEq,← hIoc]
  have HH : (∫ s in Ioi (0 : ℝ), k s) = _ := hConv
  rw [HH]
  ring
