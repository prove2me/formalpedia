-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceWriterContactFromClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:23:52.319301+00:00
-- url     : https://prove2.me/submissions/91744afb-d4ba-4b14-a41d-add9e32b0cef

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_a4.hex_d3.Thm_Kyprianou_Ch09_B1_sourceWriterContactFromNoSupremumPlateauV1
import Theorems.hex_64.hex_bd.Thm_Kyprianou_Ch09_B1_sourceSupremumNoPlateauFromClockLawV1
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Linarith

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB
set_option autoImplicit false

/-- Actual writer rule for Exercise 9.2(iii), including the regular boundary
at zero. The first strict upward entrance is used only as an almost-sure
representation, not substituted into the exercise's statement. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (x q φ : ℝ) (hx : 0 ≤ x) (hq : 0 < q)
    (hM : AEMeasurable (fun p : Ω × ℝ => pathSupAt X (↑p.2.toNNReal : WithTop ℝ≥0) p.1)
      (P.prod (expMeasure q)))
    (hLaw : (P.prod (expMeasure q)).map
      (fun p : Ω × ℝ => pathSupAt X (↑p.2.toNNReal : WithTop ℝ≥0) p.1) = expMeasure φ) :
    let σ := fun w => sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w = 0 ∧ v = (t : WithTop ℝ≥0)}
    AdmissibleStop F σ ∧
      ∀ᵐ w ∂P, σ w = tauPlus X x w ∧ (x = 0 → σ w = 0) ∧
        (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ w → max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x) ∧
        ∀ t : ℝ≥0, σ w = (t : WithTop ℝ≥0) → X t w = max x (pathSupAt X (↑t : WithTop ℝ≥0) w) := by
  intro σ
  letI : F.IsRightContinuous := ⟨by
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hX.2.2 t]
    exact le_rfl⟩
  have hPast (s t : ℝ≥0) (hst : s ≤ t) : Measurable[F t] (X s) := by
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)
  have hNull (t : ℝ≥0) (C : Set Ω) (hC : P C = 0) : MeasurableSet[F t] C := by
    rw [hX.2.1 t]
    let N := toMeasurable P C
    have hNm : @MeasurableSet Ω mΩ N := measurableSet_toMeasurable P C
    have hN0 : P N = 0 := (measure_toMeasurable (μ := P) C).trans hC
    have hNC : C ⊆ N := subset_toMeasurable P C
    let mN := MeasurableSpace.generateFrom {B : Set Ω |
      ∃ N : Set Ω, @MeasurableSet Ω mΩ N ∧ P N = 0 ∧ B ⊆ N}
    have hCn : @MeasurableSet Ω mN C := MeasurableSpace.measurableSet_generateFrom
      ⟨N, hNm, hN0, hNC⟩
    exact (show mN ≤ PerfCorrMSQ.natFiltr X t ⊔ mN from le_sup_right) C hCn
  have hStop := strictPassageStoppingTimeWithPastNullSetsV1 P F X x hPast hNull
    (hX.1.cadlag_ae.mono (fun _ h t => (h t).1))
  have hNo := sourceSupremumNoPlateauFromClockLawV1 P
    (fun t w => pathSupAt X (↑t : WithTop ℝ≥0) w) q φ x hq hM hLaw
  have hSet (t : ℝ≥0) : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Icc 0 t := by
    ext s
    exact ⟨fun h => ⟨bot_le,WithTop.coe_le_coe.mp h⟩, fun h => WithTop.coe_le_coe.mpr h.2⟩
  have hSup (w : Ω) (t : ℝ≥0) : pathSupAt X (↑t : WithTop ℝ≥0) w =
      sSup ((fun s => X s w) '' Icc 0 t) :=
    congrArg (fun C : Set ℝ≥0 => sSup ((fun s => X s w) '' C)) (hSet t)
  have hPath : ∀ᵐ w ∂P, σ w = tauPlus X x w ∧ (x = 0 → σ w = 0) ∧
        (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ w → max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x) ∧
        ∀ t : ℝ≥0, σ w = (t : WithTop ℝ≥0) → X t w = max x (pathSupAt X (↑t : WithTop ℝ≥0) w) := by
    filter_upwards [hNo, hX.1.cadlag_ae, hBV.2.2.2.1, hBV.2.2.2.2.1] with w hNo hCad hRep hS
    let f := fun t : ℝ≥0 => X t w
    have h0 : f 0 = 0 := congrFun hX.1.start_zero w
    have hGr (s t : ℝ≥0) (hst : s ≤ t) : f t ≤ f s + d * ((t : ℝ) - s) := by
      have h := hS.2 _ _ hst
      dsimp [f]
      rw [hRep s,hRep t]
      linarith
    have hB (t : ℝ≥0) : BddAbove (f '' Icc 0 t) := by
      refine ⟨d * (t : ℝ),?_⟩
      rintro _ ⟨u,hu,rfl⟩
      have hg := hGr 0 u bot_le
      rw [h0, NNReal.coe_zero, sub_zero, zero_add] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu.2) hBV.1.le)
    have hNo' : ∀ a b : ℝ≥0, a < b → ∃ r ∈ Ioo a b, sSup (f '' Icc 0 r) ≠ x := by
      simpa only [hSup, f] using hNo
    have h := sourceWriterContactFromNoSupremumPlateauV1 f x d hx h0
      (fun t => (hCad t).1) hGr hB hNo'
    have hτ : tauPlus X x w = sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ x < f t ∧ v = (t : WithTop ℝ≥0)} := by
      unfold tauPlus
      congr 1
      ext v
      constructor
      · rintro ⟨t,ht,he,hx⟩
        exact ⟨t,ht,hx,he.symm⟩
      · rintro ⟨t,ht,hx,he⟩
        exact ⟨t,ht,he.symm,hx⟩
    obtain ⟨hEq,hFreeze,hContact⟩ := h
    have hσ : σ w = tauPlus X x w := by simpa only [σ,hSup,hτ,f] using hEq
    have hF (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ σ w) :
        max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x := by
      simpa only [σ,hSup,f] using hFreeze t (by simpa only [σ,hSup,f] using ht)
    refine ⟨hσ,?_,hF,?_⟩
    · intro hx0
      by_contra! hz
      have hPos : 0 < σ w := lt_of_le_of_ne bot_le hz.symm
      obtain ⟨b,hb,hbσ⟩ : ∃ b : ℝ≥0, 0 < b ∧ (b : WithTop ℝ≥0) < σ w := by
        by_cases hs : σ w = ⊤
        · exact ⟨1,zero_lt_one,hs.symm ▸ WithTop.coe_lt_top _⟩
        · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hs
          have ha' : 0 < a := WithTop.coe_lt_coe.mp (ha.symm ▸ hPos)
          obtain ⟨b,hb,hba⟩ := exists_between ha'
          exact ⟨b,hb,ha ▸ WithTop.coe_lt_coe.mpr hba⟩
      obtain ⟨r,hr,hn⟩ := hNo' 0 b hb
      have hFr := hF r ((WithTop.coe_lt_coe.mpr hr.2).trans hbσ).le
      have hR0 : 0 ≤ sSup (f '' Icc 0 r) := h0 ▸ le_csSup (hB r) ⟨0,⟨le_rfl,bot_le⟩,rfl⟩
      apply hn
      have hFr' : max x (sSup (f '' Icc 0 r)) = x := by simpa only [hSup, f] using hFr
      rwa [hx0, max_eq_right hR0, ← hx0] at hFr'
    · intro t ht
      simpa only [σ,hSup,f] using hContact t (by simpa only [σ,hSup,f] using ht)
  refine ⟨?_,hPath⟩
  intro t
  let N := {w | σ w ≠ tauPlus X x w}
  have hN : P N = 0 := ae_iff.mp (hPath.mono fun _ h => h.1)
  let A := {w | σ w ≤ (t : WithTop ℝ≥0)}
  let B := {w | tauPlus X x w ≤ (t : WithTop ℝ≥0)}
  have hE : A = (B \ N) ∪ (A ∩ N) := by
    ext w
    by_cases hw : σ w = tauPlus X x w <;> simp [A,B,N,hw]
  rw [show {w | σ w ≤ (t : WithTop ℝ≥0)} = A from rfl, hE]
  letI : MeasurableSpace Ω := F t
  exact ((hStop.measurableSet_le t).diff (hNull t N hN)).union
    (hNull t _ (measure_mono_null inter_subset_right hN))
