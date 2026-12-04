-- Prove2me | solution 1 for consistentSimpleWindowVoidProbabilityV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:27:18.879225+00:00
-- url     : https://prove2.me/submissions/0278a073-a3e6-4062-9ffa-b1de5a376509

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_36.hex_a4.Thm_Kyprianou_Ch06_WorkerC_monotoneMultiplicativeSurvivalExp
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem adjacentShiftedWindowCountsAddV9
    {E : Type} [MeasurableSpace E] (μ : Measure (NNReal × E))
    (s u : NNReal) (B : Set E) (hB : MeasurableSet B) :
    let R : Set (NNReal × E) := {a | a.2 ∈ B}
    let pre (t : NNReal) := μ.restrict {a : NNReal × E | a.1 ≤ t}
    let next := (((μ.restrict {a : NNReal × E | s < a.1}).map
      (fun a => (a.1-s,a.2))).restrict {a : NNReal × E | a.1 ≤ u})
    pre (s+u) R = pre s R + next R := by
  let R : Set (NNReal × E) := {a | a.2 ∈ B}
  let H (t : NNReal) : Set (NNReal × E) := {a | a.1 ≤ t}
  let L : Set (NNReal × E) := {a | s < a.1}
  let f (a : NNReal × E) := (a.1 - s,a.2)
  have hR : MeasurableSet R := measurable_snd hB
  have hH (t : NNReal) : MeasurableSet (H t) := measurableSet_le measurable_fst measurable_const
  have hL : MeasurableSet L := measurableSet_lt measurable_const measurable_fst
  have hf : Measurable f := (measurable_fst.sub_const s).prodMk measurable_snd
  change (μ.restrict (H (s+u))) R =
    (μ.restrict (H s)) R + (((μ.restrict L).map f).restrict (H u)) R
  rw [Measure.restrict_apply hR,Measure.restrict_apply hR,Measure.restrict_apply hR,
    Measure.map_apply hf (hR.inter (hH u)),Measure.restrict_apply (hf (hR.inter (hH u)))]
  have he : f ⁻¹' (R ∩ H u) ∩ L = (R ∩ H (s+u)) ∩ L := by
    ext a
    change (a.2 ∈ B ∧ a.1 - s ≤ u) ∧ s < a.1 ↔
      (a.2 ∈ B ∧ a.1 ≤ s+u) ∧ s < a.1
    rw [tsub_le_iff_right,add_comm u s]
  rw [he]
  have hd : Disjoint (R ∩ H s) ((R ∩ H (s+u)) ∩ L) := by
    rw [Set.disjoint_left]
    intro a ha hb
    exact (not_lt_of_ge (show a.1 ≤ s from ha.2)) hb.2
  have hu : (R ∩ H s) ∪ ((R ∩ H (s+u)) ∩ L) = R ∩ H (s+u) := by
    ext a
    constructor
    · rintro (ha|ha)
      · exact ⟨ha.1,(show a.1 ≤ s from ha.2).trans le_self_add⟩
      · exact ha.1
    · intro ha
      by_cases h : a.1 ≤ s
      · exact Or.inl ⟨ha.1,h⟩
      · exact Or.inr ⟨ha,lt_of_not_ge h⟩
  conv_lhs => rw [← hu,measure_union hd ((hR.inter (hH _)).inter hL)]
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem finitePositiveLabelConfigurationHasEmptyInitialWindowV9
    {E : Type} [MeasurableSpace E] (μ : Measure (NNReal × E))
    (A : Set (NNReal × E)) (hPos : ∀ a ∈ A, 0 < a.1)
    (hConfig : μ = Measure.sum (fun a : A => Measure.dirac a.val))
    (B : Set E) (hB : MeasurableSet B)
    (hFin : {a ∈ A | a.1 ≤ 1 ∧ a.2 ∈ B}.Finite) :
    ∃ n : Nat, μ {a : NNReal × E | a.1 ≤ 1 / ((n : NNReal)+1) ∧ a.2 ∈ B} = 0 := by
  classical
  let U : Set (NNReal × E) := {a ∈ A | a.1 ≤ 1 ∧ a.2 ∈ B}
  have hF : U.Finite := hFin
  have hLower (V : Finset (NNReal × E)) :
      (∀ a ∈ V, 0 < a.1) → ∃ e : NNReal, 0 < e ∧ ∀ a ∈ V, e ≤ a.1 := by
    induction V using Finset.induction_on with
    | empty => exact fun _ => ⟨1,by simp⟩
    | insert a F hAF hIH =>
      intro hp
      obtain ⟨e,he,heF⟩ := hIH (fun a ha => hp a (Finset.mem_insert_of_mem ha))
      have ha : 0 < a.1 := hp a (Finset.mem_insert_self _ _)
      refine ⟨min e a.1,lt_min he ha,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (heF b hb)
  obtain ⟨e,he,hU⟩ := hLower hF.toFinset (fun a ha => hPos a (hF.mem_toFinset.mp ha).1)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e : NNReal)
  let t : NNReal := 1/((n : NNReal)+1)
  have ht : t < e := by
    have hn' : (1/e : NNReal) < (n : NNReal)+1 := hn.trans_le le_self_add
    have he' := (div_lt_iff₀ he).mp hn'
    exact (div_lt_iff₀ (show 0 < (n : NNReal)+1 by positivity)).2 (by simpa only [mul_comm] using he')
  have ht1 : t ≤ 1 := (div_le_iff₀ (show 0 < (n : NNReal)+1 by positivity)).2 (by simp)
  let R : Set (NNReal × E) := {a | a.1 ≤ t ∧ a.2 ∈ B}
  have hR : MeasurableSet R := (measurableSet_le measurable_fst measurable_const).inter (measurable_snd hB)
  refine ⟨n,?_⟩
  change μ R = 0
  rw [hConfig,Measure.sum_apply _ hR]
  have hh (a : A) : Measure.dirac a.val R = 0 := by
    have ha : a.val ∉ R := by
      intro h
      have hIn : a.val ∈ U := ⟨a.property,(show a.val.1 ≤ t from h.1).trans ht1,h.2⟩
      exact (not_le_of_gt (ht.trans_le (hU a.val (hF.mem_toFinset.mpr hIn)))) h.1
    simp [Measure.dirac_apply' _ hR,ha]
  simp_rw [hh,tsum_zero]
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (Q : NNReal → Measure Ω) (hQ : ∀ t, IsProbabilityMeasure (Q t))
    (N : Ω → Measure (NNReal × E)) (hN : Measurable N)
    (B : Set E) (hB : MeasurableSet B)
    (hFin : ∀ᵐ w ∂Q 1, ∃ A : Set (NNReal × E), (∀ a ∈ A, 0 < a.1) ∧
      N w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      {a ∈ A | a.1 ≤ 1 ∧ a.2 ∈ B}.Finite) :
    let R : Set (NNReal × E) := {a | a.2 ∈ B}
    let pre (t : NNReal) (w : Ω) := (N w).restrict {a : NNReal × E | a.1 ≤ t}
    let next (s u : NNReal) (w : Ω) := (((N w).restrict {a : NNReal × E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : NNReal × E | a.1 ≤ u}
    (∀ s u : NNReal, Measure.map (pre s) (Q (s+u)) = Measure.map (pre s) (Q s)) →
    (∀ s u : NNReal, Measure.map (fun w => (pre s w,next s u w)) (Q (s+u)) =
      (Measure.map (pre s) (Q s)).prod (Measure.map (pre u) (Q u))) →
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t : NNReal,
      Q t {w | pre t w R = 0} = ENNReal.ofReal (Real.exp (-r * (t:ℝ))) := by
  dsimp only
  let R : Set (NNReal × E) := {a | a.2 ∈ B}
  let pre (t : NNReal) (w : Ω) := (N w).restrict {a : NNReal × E | a.1 ≤ t}
  let next (s u : NNReal) (w : Ω) := (((N w).restrict {a : NNReal × E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : NNReal × E | a.1 ≤ u}
  let K (t : NNReal) : Set Ω := {w | pre t w R = 0}
  let p (t : NNReal) := Q t (K t)
  let Z : Set (Measure (NNReal × E)) := {μ | μ R = 0}
  have hR : MeasurableSet R := measurable_snd hB
  have hH (t : NNReal) : MeasurableSet {a : NNReal × E | a.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have hZ : MeasurableSet Z := measurableSet_eq_fun (Measure.measurable_coe hR) measurable_const
  have hr (S : Set (NNReal × E)) (hS : MeasurableSet S) :
      Measurable (fun μ : Measure (NNReal × E) => μ.restrict S) := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simpa only [Measure.restrict_apply hD,Function.comp_def] using Measure.measurable_coe (hD.inter hS)
  have hp (t : NNReal) : Measurable (pre t) := (hr _ (hH t)).comp hN
  have hn (s u : NNReal) : Measurable (next s u) := by
    have hf : Measurable (fun a : NNReal × E => (a.1-s,a.2)) :=
      (measurable_fst.sub_const _).prodMk measurable_snd
    have hMap : Measurable (fun μ : Measure (NNReal × E) => μ.map (fun a : NNReal × E => (a.1-s,a.2))) := by
      apply Measure.measurable_of_measurable_coe
      intro D hD
      simpa only [Function.comp_def,Measure.map_apply hf hD] using Measure.measurable_coe (hf hD)
    exact (hr _ (hH u)).comp (hMap.comp ((hr _
      (measurableSet_lt measurable_const measurable_fst)).comp hN))
  have hK (t : NNReal) : MeasurableSet (K t) := hp t hZ
  have hMono : Antitone K := by
    intro s t hst w hw
    change (pre t w) R = 0 at hw
    change (pre s w) R = 0
    rw [Measure.restrict_apply hR] at hw ⊢
    exact le_antisymm ((measure_mono
      (show R ∩ {a : NNReal × E | a.1 ≤ s} ⊆ R ∩ {a : NNReal × E | a.1 ≤ t} from
        fun _ h => ⟨h.1,(show _ ≤ s from h.2).trans hst⟩)).trans_eq hw) bot_le
  intro hCons hAdj
  have hCons' (s t : NNReal) (hst : s ≤ t) : Q t (K s) = p s := by
    have he := congrArg (fun μ : Measure (Measure (NNReal × E)) => μ Z) (hCons s (t-s))
    change (Measure.map (pre s) _) Z = (Measure.map (pre s) _) Z at he
    rw [Measure.map_apply (hp s) hZ,Measure.map_apply (hp s) hZ,
      show s+(t-s) = t by exact add_tsub_cancel_of_le hst] at he
    exact he
  have hBound (t : NNReal) : p t ≤ 1 := by
    letI := hQ t
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hAnti : Antitone p := by
    intro s t hst
    exact (measure_mono (hMono hst)).trans_eq (hCons' s t hst)
  have hMul (s u : NNReal) : p (s+u) = p s * p u := by
    letI := hQ u
    letI : IsProbabilityMeasure (Measure.map (pre u) (Q u)) :=
      Measure.isProbabilityMeasure_map (hp u).aemeasurable
    have he := congrArg (fun μ : Measure (Measure (NNReal × E) × Measure (NNReal × E)) =>
      μ (Z ×ˢ Z)) (hAdj s u)
    change (Measure.map (fun w => (pre s w,next s u w)) _) (Z ×ˢ Z) =
      ((Measure.map (pre s) _).prod (Measure.map (pre u) _)) (Z ×ˢ Z) at he
    rw [Measure.map_apply ((hp s).prodMk (hn s u)) (hZ.prod hZ),Measure.prod_prod,
      Measure.map_apply (hp s) hZ,Measure.map_apply (hp u) hZ] at he
    have hEq : (fun w => (pre s w,next s u w)) ⁻¹' (Z ×ˢ Z) = K (s+u) := by
      ext w
      change (pre s w R = 0 ∧ next s u w R = 0) ↔ pre (s+u) w R = 0
      rw [show pre (s+u) w R = pre s w R + next s u w R from
        adjacentShiftedWindowCountsAddV9 (N w) s u B hB,add_eq_zero]
    rw [hEq] at he
    exact he
  have hPos : ∃ t : NNReal, 0 < t ∧ 0 < p t := by
    let t (n : Nat) : NNReal := 1/((n : NNReal)+1)
    have ht (n : Nat) : 0 < t n := by dsimp [t]; positivity
    have ht1 (n : Nat) : t n ≤ 1 :=
      (div_le_iff₀ (show 0 < (n : NNReal)+1 by positivity)).2 (by simp)
    have hSome : ∀ᵐ w ∂Q 1, w ∈ ⋃ n, K (t n) := by
      filter_upwards [hFin] with w ⟨A,hAP,hAN,hAf⟩
      obtain ⟨n,hn⟩ := finitePositiveLabelConfigurationHasEmptyInitialWindowV9 (N w) A hAP hAN B hB hAf
      apply Set.mem_iUnion.mpr
      refine ⟨n,?_⟩
      change pre (t n) w R = 0
      rw [Measure.restrict_apply hR]
      have he : R ∩ {a : NNReal × E | a.1 ≤ t n} =
        {a : NNReal × E | a.1 ≤ t n ∧ a.2 ∈ B} := by ext a; exact and_comm
      rw [he]
      exact hn
    by_contra! hn
    have hz (n : Nat) : Q 1 (K (t n)) = 0 :=
      (hCons' _ _ (ht1 n)).trans (le_antisymm (hn _ (ht n)) bot_le)
    have hzero : Q 1 (⋃ n, K (t n)) = 0 := measure_iUnion_null hz
    have hf : Q 1 ((⋃ n, K (t n))ᶜ) = 0 := ae_iff.mp hSome
    letI := hQ 1
    have hsum := measure_add_measure_compl (μ := Q 1) (MeasurableSet.iUnion (fun n => hK (t n)))
    rw [hzero,hf,zero_add,measure_univ] at hsum
    exact zero_ne_one hsum
  obtain ⟨r,hr,he,_⟩ := Kyprianou.Ch06.WorkerC.monotoneMultiplicativeSurvivalExp p hBound hAnti hMul hPos
  exact ⟨r,hr,he⟩
