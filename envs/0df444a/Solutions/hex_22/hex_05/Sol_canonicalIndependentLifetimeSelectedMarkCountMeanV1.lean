-- Prove2me | solution 1 for canonicalIndependentLifetimeSelectedMarkCountMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:58:59.319946+00:00
-- url     : https://prove2.me/submissions/6fe2fd80-2c0c-43e4-8c60-8d1caa5257c2

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Theorems.hex_84.hex_b0.Thm_independentLifetimeAveragesCountableMarkIndicatorsV1
import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Theorems.hex_a3.hex_31.Thm_Kyprianou_Ch05_predictableTimeCoordinateV1
import Theorems.hex_dc.hex_53.Thm_Kyprianou_Ch05_jointlyPredictableENNJumpCompensationGenericV1
import Theorems.hex_ea.hex_a9.Thm_Kyprianou_Ch05_pointFamilyNonnegativeTimeKLSBridgeV1GenericV1
import Theorems.hex_53.hex_05.Thm_Kyprianou_Ch05_pointFamilyNonanticipatingFiltrationV1GenericV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology
open Classical
set_option autoImplicit false

/-- The count of a selected family of Poisson atoms before an
independent absorbing lifetime is the integral of their deterministic
survival weights against the same point random measure. -/
private theorem avgSelectedAtoms
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (mu : Measure (WithTop NNReal)) [IsProbabilityMeasure mu]
    (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → ℝ × E)
    (hK : ∀ n, Measurable (K n))
    (hZ : ∀ i j, Measurable (Z i j))
    (B : Set E) (hB : MeasurableSet B) (h : NNReal) (eta : ℝ)
    (hLife : ∀ s : NNReal,
      mu (Ioi (s:WithTop NNReal)) = ENNReal.ofReal (Real.exp (-eta*(s:ℝ)))) :
    (∫⁻ z : Ω × WithTop NNReal, ∑' i : ℕ × ℕ,
      if i.2 < K i.1 z.1 ∧ (Z i.1 i.2 z.1).1 ∈ Ioc 0 (h:ℝ) ∧
        (Z i.1 i.2 z.1).2 ∈ B ∧
        ((Z i.1 i.2 z.1).1.toNNReal:WithTop NNReal) < z.2
      then (1:ENNReal) else 0 ∂(P.prod mu)) =
    ∫⁻ w, ∫⁻ z : ℝ × E in Ioc 0 (h:ℝ) ×ˢ B,
      ENNReal.ofReal (Real.exp (-eta*z.1)) ∂(poissonRandomMeasure K Z w) ∂P := by
  classical
  let A (i : ℕ × ℕ) : Set Ω :=
    {w | i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 ∈ Ioc 0 (h:ℝ) ∧ (Z i.1 i.2 w).2 ∈ B}
  let T (i : ℕ × ℕ) (w : Ω) : NNReal := (Z i.1 i.2 w).1.toNNReal
  let D : Set (ℝ × E) := Ioc 0 (h:ℝ) ×ˢ B
  let W (t : ℝ) := ENNReal.ofReal (Real.exp (-eta*t))
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hD : MeasurableSet D := measurableSet_Ioc.prod hB
  have hT (i : ℕ × ℕ) : Measurable (T i) :=
    continuous_real_toNNReal.measurable.comp (hZ i.1 i.2).fst
  have hA (i : ℕ × ℕ) : MeasurableSet (A i) :=
    (measurableSet_lt measurable_const (hK i.1)).inter
      (((hZ i.1 i.2).fst measurableSet_Ioc).inter ((hZ i.1 i.2).snd hB))
  calc
    _ = ∫⁻ z : Ω × WithTop NNReal, ∑' i : ℕ × ℕ,
        if z.1 ∈ A i ∧ (T i z.1:WithTop NNReal) < z.2 then (1:ENNReal) else 0 ∂(P.prod mu) := by
      apply lintegral_congr
      intro z
      apply tsum_congr
      intro i
      simp only [A,T,mem_ofPred_eq,and_assoc]
    _ = ∫⁻ w, ∑' i : ℕ × ℕ, if w ∈ A i then W (T i w) else 0 ∂P := by
      convert independentLifetimeAveragesCountableMarkIndicatorsV1 P mu T hT A hA eta hLife using 1 <;>
        apply lintegral_congr <;> intro w <;> apply tsum_congr <;> intro i <;>
        split_ifs <;> rfl
    _ = _ := by
      apply lintegral_congr
      intro w
      rw [← lintegral_indicator hD,pointFamilyPairLIntegralV1 K Z w
        (D.indicator (fun z => W z.1)) ((hW.comp measurable_fst).indicator hD)]
      apply tsum_congr
      intro i
      by_cases hk : i.2 < K i.1 w
      · rw [if_pos hk]
        by_cases hSel : Z i.1 i.2 w ∈ D
        · have ha : w ∈ A i := ⟨hk,hSel.1,hSel.2⟩
          rw [if_pos ha,indicator_of_mem hSel]
          have h0 : 0 ≤ (Z i.1 i.2 w).1 :=
            (show (0:ℝ) < (Z i.1 i.2 w).1 from hSel.1.1).le
          exact congrArg W (Real.coe_toNNReal _ h0)
        · have hn : w ∉ A i := fun hw => hSel ⟨hw.2.1,hw.2.2⟩
          rw [if_neg hn,indicator_of_notMem hSel]
      · have hn : w ∉ A i := fun hw => hk hw.1
        rw [if_neg hk,if_neg hn]

/-- The survival-weighted count of selected marks during the first h
local-time units has mean the intensity of the selected mark set times
the integrated exponential survival probability. It holds with infinite
mark intensity, without converting an extended expectation to real. -/
private theorem weightedMarkMeans
    {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (nu : Measure E) [SigmaFinite nu]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P nu)
    (hFuture : ∀ (u v : NNReal) (B : Set E),
      u ≤ v → MeasurableSet B →
        Indep
          (MeasurableSpace.comap (fun w => N.N w (Ioc (u:ℝ) (v:ℝ) ×ˢ B))
            inferInstance) (F u) P)
    (A : Set E) (hA : MeasurableSet A) (eta : ℝ) (h : NNReal) :
    (∫⁻ w, ∫⁻ z : ℝ × E in Ioc (0:ℝ) (h:ℝ) ×ˢ A,
      ENNReal.ofReal (Real.exp (-eta*z.1)) ∂(N.N w) ∂P) =
      (∫⁻ s : ℝ in Ioc (0:ℝ) (h:ℝ), ENNReal.ofReal (Real.exp (-eta*s)) ∂volume) *
        nu A := by
  classical
  let W (s : ℝ) := ENNReal.ofReal (Real.exp (-eta*s))
  let G (s : ℝ) (z : E) (_w : Ω) := if 0 < s ∧ z ∈ A then W s else 0
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id))
  let m := F.predictable.prod (inferInstance : MeasurableSpace E)
  have hTime : Measurable[m] (fun z : (NNReal × Ω) × E => (z.1.1:ℝ)) :=
    measurable_coe_nnreal_real.comp ((predictableTimeCoordinateV1 F).comp measurable_fst)
  have hPsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Ω) × E => G (z.1.1:ℝ) z.2 z.1.2) :=
    (hW.comp hTime).ite ((measurableSet_lt measurable_const hTime).inter
      (hA.preimage measurable_snd)) measurable_const
  have hComp := jointlyPredictableENNJumpCompensationGenericV1 P nu F N hFuture G hPsi h
  let D : Set (ℝ × E) := Ioi (0:ℝ) ×ˢ A
  let C : Set (ℝ × E) := Icc (0:ℝ) (h:ℝ) ×ˢ (univ : Set E)
  have hD : MeasurableSet D := measurableSet_Ioi.prod hA
  have hCut : D ∩ C = Ioc (0:ℝ) (h:ℝ) ×ˢ A := by
    ext p
    constructor
    · rintro ⟨hh,hh'⟩
      exact ⟨⟨hh.1,hh'.1.2⟩,hh.2⟩
    · rintro ⟨hh,ha⟩
      exact ⟨⟨hh.1,ha⟩,⟨⟨hh.1.le,hh.2⟩,mem_univ _⟩⟩
  have hL (w : Ω) :
      (∫⁻ z : ℝ × E in Ioc (0:ℝ) (h:ℝ) ×ˢ A, W z.1 ∂(N.N w)) =
      (∫⁻ z : ℝ × E in C, G z.1 z.2 w ∂(N.N w)) := by
    have hh : (fun z : ℝ × E => G z.1 z.2 w) = D.indicator (fun z => W z.1) := by
      funext z
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz,show G z.1 z.2 w = _ from if_pos hz]
      · rw [indicator_of_notMem hz,show G z.1 z.2 w = _ from if_neg hz]
    rw [hh,lintegral_indicator hD,Measure.restrict_restrict hD,hCut]
  have hInner (s : ℝ) (w : Ω) :
      (∫⁻ x, G s x w ∂nu) = (Ioi (0:ℝ)).indicator W s * nu A := by
    by_cases hs : 0 < s
    · have hh : (fun x : E => G s x w) = A.indicator (fun _ => W s) := by
        funext x
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx,show G s x w = _ from if_pos ⟨hs,hx⟩]
        · rw [indicator_of_notMem hx,show G s x w = _ from if_neg (fun h => hx h.2)]
      rw [hh,lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,
        indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs)]
    · have hh : (fun x : E => G s x w) = 0 := by
        funext x
        exact if_neg (fun h => hs h.1)
      simp [hh,indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs)]
      exact lintegral_zero
  have hR (w : Ω) :
      (∫⁻ s : ℝ in Icc (0:ℝ) (h:ℝ), (∫⁻ x, G s x w ∂nu) ∂volume) =
        (∫⁻ s : ℝ in Ioc (0:ℝ) (h:ℝ), W s ∂volume) * nu A := by
    have hCut' : Ioi (0:ℝ) ∩ Icc (0:ℝ) (h:ℝ) = Ioc (0:ℝ) (h:ℝ) := by
      ext s
      exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,⟨a.1.le,a.2⟩⟩⟩
    simp_rw [hInner]
    rw [lintegral_mul_const _ (hW.indicator measurableSet_Ioi),lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,hCut']
  change (∫⁻ w, ∫⁻ z : ℝ × E in Ioc (0:ℝ) (h:ℝ) ×ˢ A, W z.1 ∂(N.N w) ∂P) = _
  simp_rw [hL]
  rw [show (∫⁻ w, ∫⁻ z in C, G z.1 z.2 w ∂(N.N w) ∂P) =
    (∫⁻ w, ∫⁻ s : ℝ in Icc (0:ℝ) (h:ℝ), (∫⁻ x, G s x w ∂nu) ∂volume ∂P) from hComp]
  simp_rw [hR]
  simp [W,neg_mul]

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Nonempty E]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (nu : Measure E) [SigmaFinite nu]
    (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod nu) Q)
    (mu : Measure (WithTop NNReal)) [IsProbabilityMeasure mu]
    (B : Set E) (hB : MeasurableSet B) (h : NNReal) (eta : ℝ)
    (hLife : ∀ s : NNReal,
      mu (Ioi (s:WithTop NNReal)) = ENNReal.ofReal (Real.exp (-eta*(s:ℝ)))) :
    (∫⁻ z : Ω × WithTop NNReal, ∑' i : ℕ × ℕ,
      if i.2 < K i.1 z.1 ∧ (Z i.1 i.2 z.1).1 ∈ Ioc 0 (h:ℝ) ∧
        (Z i.1 i.2 z.1).2 ∈ B ∧
        ((Z i.1 i.2 z.1).1.toNNReal:WithTop NNReal) < z.2
      then (1:ENNReal) else 0 ∂(Q.prod mu)) =
      (∫⁻ s : ℝ in Ioc (0:ℝ) (h:ℝ), ENNReal.ofReal (Real.exp (-eta*s)) ∂volume) *
        nu B := by
  classical
  obtain ⟨N,hN⟩ := pointFamilyNonnegativeTimeKLSBridgeV1GenericV1 Q nu K Z hd
  obtain ⟨F,hFuture,_⟩ := pointFamilyNonanticipatingFiltrationV1GenericV1 Q nu K Z hd N hN
  let D : Set (ℝ × E) := Ioc (0:ℝ) (h:ℝ) ×ˢ B
  have hD : MeasurableSet D := measurableSet_Ioc.prod hB
  have hSub : D ⊆ Ici (0:ℝ) ×ˢ (Set.univ : Set E) := by
    intro z hz
    exact ⟨(mem_Ioc.mp hz.1).1.le,mem_univ _⟩
  calc
    _ = ∫⁻ w, ∫⁻ z : ℝ × E in D,
      ENNReal.ofReal (Real.exp (-eta*z.1)) ∂(poissonRandomMeasure K Z w) ∂Q :=
      avgSelectedAtoms Q mu K Z hd.measurable_count hd.measurable_point B hB h eta hLife
    _ = ∫⁻ w, ∫⁻ z : ℝ × E in D,
      ENNReal.ofReal (Real.exp (-eta*z.1)) ∂(N.N w) ∂Q := by
      apply lintegral_congr
      intro w
      rw [hN w,Measure.restrict_restrict hD,Set.inter_eq_left.mpr hSub]
    _ = _ := weightedMarkMeans Q nu F N hFuture B hB eta h
