-- Prove2me | solution 1 for restartPathAndUnusedMarksUnderMixedSelectionV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:34:08.553155+00:00
-- url     : https://prove2.me/submissions/7e31b03e-a6be-4826-a0a9-6d63be4e1d50

import Theorems.hex_c0.hex_77.Thm_commonJointRestartLawOnMarkedCrossingsV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Process.Basic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem restartPathAndUnusedMarksUnderIndependentSelectionV8
    {Ω A B C Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Ω → A) (unused : Ω → B) (path : Ω → C) (restart : C → Y)
    (hPast : Measurable past) (hUnused : Measurable unused) (hPath : Measurable path)
    (hRestart : Measurable restart)
    (hM : IndepFun past unused P)
    (hX : IndepFun (fun w => (past w,unused w)) path P)
    (S : Set A) (hS : MeasurableSet S) (T : Set C) (hT : MeasurableSet T)
    (μ : Measure Y)
    (hLaw : Measure.map (restart ∘ path) (P.restrict (path ⁻¹' T)) =
      (P (path ⁻¹' T)) • μ) :
    let alive : Set Ω := past ⁻¹' S ∩ path ⁻¹' T
    Measure.map (fun w => (restart (path w),unused w)) (P.restrict alive) =
      (P alive) • (μ.prod (Measure.map unused P)) := by
  dsimp only
  let alive : Set Ω := past ⁻¹' S ∩ path ⁻¹' T
  let p (w : Ω) := (past w,unused w)
  let q (w : Ω) := (restart (path w),unused w)
  have hq : Measurable q := (hRestart.comp hPath).prodMk hUnused
  letI : IsProbabilityMeasure (Measure.map unused P) :=
    Measure.isProbabilityMeasure_map hUnused.aemeasurable
  have halive : P alive = P (past ⁻¹' S) * P (path ⁻¹' T) := by
    exact (hX.comp measurable_fst measurable_id).measure_inter_preimage_eq_mul S T hS hT
  change Measure.map q (P.restrict alive) = (P alive) • μ.prod (Measure.map unused P)
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hq (hU.prod hV),Measure.restrict_apply (hq (hU.prod hV)),
    Measure.smul_apply,smul_eq_mul,Measure.prod_prod,Measure.map_apply hUnused hV]
  have he : q ⁻¹' (U ×ˢ V) ∩ alive = p ⁻¹' (S ×ˢ V) ∩ path ⁻¹' (restart ⁻¹' U ∩ T) := by
    ext w
    change (restart (path w) ∈ U ∧ unused w ∈ V) ∧ (past w ∈ S ∧ path w ∈ T) ↔
      (past w ∈ S ∧ unused w ∈ V) ∧ (restart (path w) ∈ U ∧ path w ∈ T)
    tauto
  have hE : P (path ⁻¹' (restart ⁻¹' U ∩ T)) = (P (path ⁻¹' T)) * μ U := by
    have h := congrArg (fun m : Measure Y => m U) hLaw
    change Measure.map (restart ∘ path) (P.restrict (path ⁻¹' T)) U = ((P (path ⁻¹' T)) • μ) U at h
    rw [Measure.map_apply (hRestart.comp hPath) hU,
      Measure.restrict_apply ((hRestart.comp hPath) hU),Measure.smul_apply,smul_eq_mul] at h
    exact h
  rw [he,hX.measure_inter_preimage_eq_mul (S ×ˢ V) (restart ⁻¹' U ∩ T) (hS.prod hV)
      ((hRestart hU).inter hT),hE,halive]
  change P (past ⁻¹' S ∩ unused ⁻¹' V) * (P (path ⁻¹' T) * μ U) =
    (P (past ⁻¹' S) * P (path ⁻¹' T)) * (μ U * P (unused ⁻¹' V))
  rw [hM.measure_inter_preimage_eq_mul S V hS hV]
  ac_rfl


theorem solution
    {Ω A B C K Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace K] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Ω → A) (unused : Ω → B) (path : Ω → C) (history : C → K) (restart : C → Y)
    (hPast : Measurable past) (hUnused : Measurable unused) (hPath : Measurable path)
    (hHistory : Measurable history) (hRestart : Measurable restart)
    (hM : IndepFun past unused P)
    (hX : IndepFun (fun w => (past w,unused w)) path P)
    (T : Set C) (hT : MeasurableSet T) (μ : Measure Y) [IsProbabilityMeasure μ]
    (hLaw : ∀ V : Set K, MeasurableSet V →
      Measure.map (restart ∘ path) (P.restrict (path ⁻¹' (history ⁻¹' V ∩ T))) =
      (P (path ⁻¹' (history ⁻¹' V ∩ T))) • μ)
    (S : Set (A × K)) (hS : MeasurableSet S) :
    let selected (w : Ω) := (past w,history (path w))
    let alive := selected ⁻¹' S ∩ path ⁻¹' T
    Measure.map (fun w => (restart (path w),unused w)) (P.restrict alive) =
      (P alive) • (μ.prod (Measure.map unused P)) := by
  dsimp only
  let h (w : Ω) := (past w,history (path w))
  let g (w : Ω) := (restart (path w),unused w)
  let C₀ : Set Ω := path ⁻¹' T
  have hh : Measurable h := hPast.prodMk (hHistory.comp hPath)
  have hg : Measurable g := (hRestart.comp hPath).prodMk hUnused
  have hC₀ : MeasurableSet C₀ := hPath hT
  letI : IsProbabilityMeasure (Measure.map unused P) :=
    Measure.isProbabilityMeasure_map hUnused.aemeasurable
  change Measure.map g (P.restrict (h ⁻¹' S ∩ C₀)) =
    (P (h ⁻¹' S ∩ C₀)) • (μ.prod (Measure.map unused P))
  apply Measure.ext_prod
  intro U V hU hV
  let D : Set Ω := g ⁻¹' (U ×ˢ V) ∩ C₀
  let c := μ U * P (unused ⁻¹' V)
  have hD : MeasurableSet D := (hg (hU.prod hV)).inter hC₀
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hsmall : Measure.map h (P.restrict D) = c • Measure.map h (P.restrict C₀) := by
    apply Measure.ext_prod
    intro R W hR hW
    rw [Measure.map_apply hh (hR.prod hW),Measure.restrict_apply (hh (hR.prod hW)),
      Measure.smul_apply, smul_eq_mul,Measure.map_apply hh (hR.prod hW),
      Measure.restrict_apply (hh (hR.prod hW))]
    have hi := restartPathAndUnusedMarksUnderIndependentSelectionV8 P past unused path restart
      hPast hUnused hPath hRestart hM hX R hR (history ⁻¹' W ∩ T)
      ((hHistory hW).inter hT) μ (hLaw W hW)
    dsimp only at hi
    change Measure.map g (P.restrict (past ⁻¹' R ∩ path ⁻¹' (history ⁻¹' W ∩ T))) = _ at hi
    have hj := congrArg (fun m : Measure (Y × B) => m (U ×ˢ V)) hi
    change (Measure.map g _) (U ×ˢ V) = ((P _) • μ.prod (Measure.map unused P)) (U ×ˢ V) at hj
    rw [Measure.map_apply hg (hU.prod hV),Measure.restrict_apply (hg (hU.prod hV)),
      Measure.smul_apply,smul_eq_mul,Measure.prod_prod,Measure.map_apply hUnused hV] at hj
    have hE : past ⁻¹' R ∩ path ⁻¹' (history ⁻¹' W ∩ T) = h ⁻¹' (R ×ˢ W) ∩ C₀ := by
      ext w
      change (past w ∈ R ∧ history (path w) ∈ W ∧ w ∈ C₀) ↔
        (past w ∈ R ∧ history (path w) ∈ W) ∧ w ∈ C₀
      exact and_assoc.symm
    rw [hE] at hj
    calc
      _ = P (g ⁻¹' (U ×ˢ V) ∩ (h ⁻¹' (R ×ˢ W) ∩ C₀)) := by
        congr 1
        ext w
        change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
        tauto
      _ = _ := hj.trans (mul_comm _ _)
  have he := congrArg (fun m : Measure (A × K) => m S) hsmall
  change (Measure.map h (P.restrict D)) S = (c • Measure.map h (P.restrict C₀)) S at he
  rw [Measure.map_apply hh hS,Measure.restrict_apply (hh hS),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply hh hS,Measure.restrict_apply (hh hS)] at he
  rw [Measure.map_apply hg (hU.prod hV),Measure.restrict_apply (hg (hU.prod hV)),
    Measure.smul_apply,smul_eq_mul,Measure.prod_prod,Measure.map_apply hUnused hV]
  calc
    _ = P (h ⁻¹' S ∩ D) := by
      congr 1
      ext w
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
      tauto
    _ = _ := he.trans (mul_comm _ _)
