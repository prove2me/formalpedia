-- Prove2me | solution 1 for stoppedExcursionEqualGridJointVoidFactorizationV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:43:24.395731+00:00
-- url     : https://prove2.me/submissions/c6487ef7-47c2-4d30-9d9b-4e29939edf05

import Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (d : NNReal) (B : Nat → Set ExcursionMarkV2) (hB : ∀ i, MeasurableSet (B i)) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    ∀ n : Nat, Q ((n:NNReal)*d) {w | ∀ i ∈ Finset.range n,
      config w (Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ B i) = 0} =
      ∏ i ∈ Finset.range n, Q d {w | config w {a : E | a.1 ≤ d ∧ a.2 ∈ B i} = 0} := by
  classical
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  let Z (i : Nat) : Set E := Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ B i
  let V (i : Nat) : Set E := {a | a.1 ≤ d ∧ a.2 ∈ B i}
  let A (n : Nat) : Set (Measure E) := {μ | ∀ i ∈ Finset.range n, μ (Z i) = 0}
  let M (n : Nat) : Set Ω := config ⁻¹' A n
  let p (i : Nat) := Q d {w | config w (V i) = 0}
  have hM (n : Nat) : MeasurableSet (A n) := by
    have he : A n = ⋂ i : Finset.range n, {μ : Measure E | μ (Z i) = 0} := by
      ext μ
      simp only [A,Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun
      (Measure.measurable_coe (measurableSet_Ioc.prod (hB i.val))) measurable_const)
  have hPr (t : NNReal) : IsProbabilityMeasure (Q t) := by
    constructor
    change (((P (alive t))⁻¹ • P.restrict (alive t)) : Measure Ω) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel
        ((hSurv t).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (measure_ne_top _ _)]
  let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
  have hr (S : Set E) (hS : MeasurableSet S) : Measurable (fun μ : Measure E => μ.restrict S) := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simpa only [Measure.restrict_apply hD,Function.comp_def] using Measure.measurable_coe (hD.inter hS)
  have hpre (t : NNReal) : Measurable (pre t) :=
    (hr _ (measurableSet_le measurable_fst measurable_const)).comp hConfig
  change ∀ n : Nat, Q ((n:NNReal)*d) (M n) = ∏ i ∈ Finset.range n, p i
  intro n
  induction n with
  | zero =>
    have h : M 0 = Set.univ := by ext w; simp [M,A]
    letI := hPr 0
    simp [h,measure_univ]
  | succ n ih =>
    let s : NNReal := (n:NNReal)*d
    let R : Set E := {a | a.2 ∈ B n}
    let C : Set (Measure E) := {μ | μ R = 0}
    have hR : MeasurableSet R := measurable_snd (hB n)
    have hC : MeasurableSet C := measurableSet_eq_fun (Measure.measurable_coe hR) measurable_const
    let g (a : E) := (a.1-s,a.2)
    let L : Set E := {a | s < a.1}
    let U : Set E := {a | a.1 ≤ d}
    let next (w : Ω) := (((config w).restrict L).map g).restrict U
    have hL : MeasurableSet L := measurableSet_lt measurable_const measurable_fst
    have hU : MeasurableSet U := measurableSet_le measurable_fst measurable_const
    have hg : Measurable g := (measurable_fst.sub_const _).prodMk measurable_snd
    have hMap : Measurable (fun μ : Measure E => μ.map g) := by
      apply Measure.measurable_of_measurable_coe
      intro D hD
      simpa only [Measure.map_apply hg hD,Function.comp_def] using Measure.measurable_coe (hg hD)
    have hn : Measurable next := (hr U hU).comp (hMap.comp ((hr L hL).comp hConfig))
    have hPart : pre s ⁻¹' A n = M n := by
      ext w
      have hCut (i : Nat) (hi : i ∈ Finset.range n) : Z i ⊆ {a : E | a.1 ≤ s} := by
        intro a ha
        exact (show a.1 ≤ (((i+1:Nat):NNReal)*d) from ha.1.2).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (by positivity))
      change (∀ i ∈ Finset.range n, (pre s w) (Z i) = 0) ↔ ∀ i ∈ Finset.range n, config w (Z i) = 0
      have hEq (i : Nat) (hi : i ∈ Finset.range n) : (pre s w) (Z i) = config w (Z i) := by
        rw [show pre s w = (config w).restrict {a : E | a.1 ≤ s} from rfl,
          Measure.restrict_apply (measurableSet_Ioc.prod (hB i)),Set.inter_eq_left.mpr (hCut i hi)]
      exact ⟨fun h i hi => (hEq i hi).symm ▸ h i hi,
        fun h i hi => hEq i hi ▸ h i hi⟩
    have hSingle : pre d ⁻¹' C = {w | config w (V n) = 0} := by
      ext w
      change ((config w).restrict U) R = 0 ↔ config w (V n) = 0
      rw [Measure.restrict_apply hR]
      have he : R ∩ U = V n := by ext a; exact and_comm
      rw [he]
    have hLast : next ⁻¹' C = {w | config w (Z n) = 0} := by
      ext w
      change (((config w).restrict L).map g).restrict U R = 0 ↔ config w (Z n) = 0
      rw [Measure.restrict_apply hR,Measure.map_apply hg (hR.inter hU),
        Measure.restrict_apply (hg (hR.inter hU))]
      have he : g ⁻¹' (R ∩ U) ∩ L = Z n := by
        ext a
        change (a.2 ∈ B n ∧ a.1-s ≤ d) ∧ s < a.1 ↔
          (s < a.1 ∧ a.1 ≤ (((n+1:Nat):NNReal)*d)) ∧ a.2 ∈ B n
        rw [tsub_le_iff_right]
        simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← show s = (n:NNReal)*d from rfl]
        rw [add_comm d s]
        tauto
      rw [he]
    have hEq : (fun w => (pre s w,next w)) ⁻¹' (A n ×ˢ C) = M (n+1) := by
      rw [show (fun w => (pre s w,next w)) ⁻¹' (A n ×ˢ C) = pre s ⁻¹' A n ∩ next ⁻¹' C from rfl,hPart,hLast]
      ext w
      change ((∀ i ∈ Finset.range n, config w (Z i) = 0) ∧ config w (Z n) = 0) ↔
        ∀ i ∈ Finset.range (n+1), config w (Z i) = 0
      rw [Finset.range_add_one,Finset.forall_mem_insert]
      exact and_comm
    have hAdj : Measure.map (fun w => (pre s w,next w)) (Q (s+d)) =
        (Measure.map (pre s) (Q s)).prod (Measure.map (pre d) (Q d)) :=
      stoppedExcursionNormalizedAdjacentProductLawV9 P life term config hLife hConfig q hSurv hReg s d
    letI := hPr d
    letI : IsProbabilityMeasure (Measure.map (pre d) (Q d)) :=
      Measure.isProbabilityMeasure_map (hpre d).aemeasurable
    have h := congrArg (fun μ : Measure (Measure E × Measure E) => μ (A n ×ˢ C)) hAdj
    change (Measure.map (fun w => (pre s w,next w)) _) (A n ×ˢ C) =
      ((Measure.map (pre s) _).prod (Measure.map (pre d) _)) (A n ×ˢ C) at h
    rw [Measure.map_apply ((hpre s).prodMk hn) ((hM n).prod hC),Measure.prod_prod,
      Measure.map_apply (hpre s) (hM n),Measure.map_apply (hpre d) hC,hEq,hPart,hSingle] at h
    have he : (((n+1:Nat):NNReal)*d) = s+d := by simp only [s,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [he,Finset.prod_range_succ,h]
    exact congrArg (fun x : ENNReal => x*p n) ih
