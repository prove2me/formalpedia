-- Prove2me | solution 1 for Noba2021.Bridges.candidateFullDensityProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:15:47.648382+00:00
-- url     : https://prove2.me/submissions/e8e5378e-f40c-4a58-bf66-fd925010ed3c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_dd.hex_72.Thm_Noba2021_exit_continuity
import Theorems.hex_62.hex_c4.Thm_Noba2021_lemma5_4
import Theorems.hex_5a.hex_0c.Thm_Noba2021_Bridges_barrierReserveIntegral
import Theorems.hex_09.hex_42.Thm_Noba2021_Bridges_candidateAntitoneInteriorDensity
import Theorems.hex_65.hex_50.Thm_Noba2021_Bridges_barrierDensityGlobalProfile
import Theorems.hex_e2.hex_c0.Thm_Noba2021_Bridges_upperReflectedExitTransform

import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
    let a := candidate M q β
    let f := v M q β a
    ∃ d : ℝ → ℝ, Continuous f ∧ Antitone d ∧ (∀ x, d x ∈ Icc 1 β) ∧
      (∀ x ≥ a, d x = 1) ∧ (∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) ∧
      (¬ BV M → ∀ x > 0, d x =
        β * ∫ ω, disc q (firstBelow (upper M a (min x a)) 0 ω) ∂P) := by
  dsimp only
  let a := candidate M q β
  let f := v M q β a
  obtain ⟨_,_,ha,hE,_,_,_,_,hUBV⟩ := Noba2021.candidate_properties P F M hM q hq hreg β hβ
  obtain ⟨hF,hhi,hlo⟩ := Noba2021.lemma5_4 P F M hM q hq β a hE
  rcases eq_or_lt_of_le ha with hz|hp
  · obtain ⟨d,hDm,hdB,hdA,_,hprim⟩ :=
      Noba2021.Bridges.barrierDensityGlobalProfile f (fun _ => 1) a β ha hβ.le
      antitone_const (fun _ _ => ⟨le_rfl,hβ.le⟩) hlo hhi (fun x hx => by
        have he : x = 0 := le_antisymm (hx.2.trans_eq hz.symm) hx.1
        simp [he])
    exact ⟨d,hF,hDm,hdB,hdA,hprim,fun hv => False.elim ((hUBV hv).1.ne' hz.symm)⟩
  let g (x : ℝ) := phiUp M q a x + β*phiDown M q a x
  obtain ⟨d,hDm,hdA,hdB,hdg⟩ :=
    Noba2021.Bridges.candidateAntitoneInteriorDensity P F M hM q hq hreg β hβ hp
  obtain ⟨hu,hd,hAE,hC⟩ := Noba2021.exit_continuity P F M hM q hq a hp
  have hprim (x : ℝ) (hx : x ∈ Icc 0 a) : f x-f 0 = ∫ u in (0:ℝ)..x, g u := by
    obtain ⟨hL,hR⟩ := Noba2021.Bridges.barrierReserveIntegral M hM q a 0 x hq hp le_rfl hx.1 hx.2
    have huI : IntervalIntegrable (phiUp M q a) volume 0 x :=
      (hu.monotoneOn (uIcc 0 x)).intervalIntegrable
    have hdI : IntervalIntegrable (phiDown M q a) volume 0 x :=
      (hd.antitoneOn (uIcc 0 x)).intervalIntegrable
    unfold g
    rw [intervalIntegral.integral_add huI (hdI.const_mul β),intervalIntegral.integral_const_mul,
      ← hL,← hR]
    dsimp [f,v]
    ring
  have hprimD (x : ℝ) (hx : x ∈ Icc 0 a) : f x-f 0 = ∫ u in (0:ℝ)..x, d u := by
    rw [hprim x hx,intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1]
    have hsub : Ioc (0:ℝ) x ⊆ Icc 0 a := fun _ ht => ⟨ht.1.le,ht.2.trans hx.2⟩
    have hμ : volume.restrict (Ioc (0:ℝ) x) ≤ volume.restrict (Icc 0 a) :=
      Measure.restrict_mono_set volume hsub
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
      apply ae_iff.mpr
      have hh : {t : ℝ | ¬ t ≠ a} = {a} := by ext t; simp
      rw [hh]
      exact measure_singleton a
    have ha' : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0:ℝ) x), t ≠ a :=
      ae_mono Measure.restrict_le_self hn
    apply integral_congr_ae
    filter_upwards [ae_mono hμ hAE,ae_restrict_mem measurableSet_Ioc,ha'] with t hct ht hta
    have hit : t ∈ Ioo (0:ℝ) a := ⟨ht.1,(ht.2.trans hx.2).lt_of_ne hta⟩
    exact (hdg t hit hct.1 hct.2).symm
  obtain ⟨D,hDM,hDB,hDA,hDi,hP⟩ := Noba2021.Bridges.barrierDensityGlobalProfile f d a β ha hβ.le
    hDm hdB hlo hhi hprimD
  refine ⟨D,hF,hDM,hDB,hDA,hP,fun hBV x hx => ?_⟩
  have hν := (hUBV hBV).2
  rcases le_or_gt a x with hax|hxa
  · rw [hDA x hax,min_eq_right hax]
    exact hν.symm
  · obtain ⟨hCU,hCD⟩ := hC hBV
    rw [hDi x ⟨hx,hxa⟩,hdg x ⟨hx,hxa⟩
      (hCU x ⟨hx.le,hxa.le⟩) (hCD x ⟨hx.le,hxa.le⟩),min_eq_left hxa.le]
    rw [Noba2021.Bridges.upperReflectedExitTransform M q a x hq hp ⟨hx.le,hxa.le⟩]
    calc
      _ = phiUp M q a x*(β*nu M q a)+β*phiDown M q a x := by rw [hν,mul_one]
      _ = _ := by ring
