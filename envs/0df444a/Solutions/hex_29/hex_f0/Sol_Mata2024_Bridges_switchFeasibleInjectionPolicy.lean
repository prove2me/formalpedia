-- Prove2me | solution 1 for Mata2024.Bridges.switchFeasibleInjectionPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:46:10.999333+00:00
-- url     : https://prove2.me/submissions/793f6923-2176-4a01-ab00-3633ad181973

import Theorems.hex_5e.hex_de.Thm_Mata2024_Bridges_switchEnvelopeSpecification
import Theorems.hex_68.hex_fe.Thm_Mata2024_Bridges_switchAdaptedCadlagModification
import Theorems.hex_57.hex_2c.Thm_Mata2024_Bridges_discountedRegulatorsFromSegmentBounds
import Theorems.hex_8e.hex_36.Thm_Mata2024_Bridges_discountStieltjes
import Theorems.hex_b6.hex_e7.Thm_Mata2024_Bridges_regulatorPathDiscountClip
import Theorems.hex_01.hex_03.Thm_Noba2021_Bridges_adaptedRunningSupFromCadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (i : E) :
    ∃ π : Policy Ω, (∀ t ω, π.L t ω = 0) ∧ ∀ x ≥ 0, switchAdmissible S i x π := by
  obtain ⟨Z,hZa,hZ0,hZc,hZX⟩ := Mata2024.Bridges.switchAdaptedCadlagModification S hS.1 i
  obtain ⟨a,c,B,ha,hkBound,hB,hF,henv⟩ := Mata2024.Bridges.switchEnvelopeSpecification S hS i
  let P := S.Pmap i
  let Y (t : ℝ≥0) (ω : Ω) := - Z t ω
  let R (t : ℝ≥0) (ω : Ω) := LevyExtrema.SBA.runSup (fun u => Y u ω) t
  let π : Policy Ω := ⟨fun _ _ => 0,R⟩
  have hYa : Adapted (S.Fmap i) Y := fun t => (hZa t).neg
  have hY0 (ω : Ω) : Y 0 ω = 0 := by simp [Y,hZ0]
  have hYc (ω : Ω) : IsCadlag (fun t => Y t ω) := by
    intro t
    obtain ⟨hr,v,hv⟩ := hZc ω t
    exact ⟨hr.neg,-v,hv.neg⟩
  have hRa : Adapted (S.Fmap i) R :=
    Noba2021.Bridges.adaptedRunningSupFromCadlag (S.Fmap i) Y hYa hYc hY0
  have hR (ω : Ω) := Noba2021.Bridges.runningSupForCadlag (fun u => Y u ω) (hYc ω) (hY0 ω)
  have hπ : IsPolicy (P:=P) (F:=S.Fmap i) π :=
    ⟨fun _ => measurable_const,hRa,ae_of_all _ fun ω =>
      ⟨monotone_const,(hR ω).1,le_rfl,((hR ω).2.1 0).2,fun _ => continuousWithinAt_const,(hR ω).2.2⟩⟩
  have hrFin : switchNPV S i R < ⊤ := by
    let W (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    let K (ω : Ω) := ∑' n,W n ω*B n ω
    have H : ∀ᵐ ω ∂P, (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
        ∂pathMeasure (fun u => R u ω)) ≤ K ω := by
      filter_upwards [hZX,henv] with ω ho hEnv
      let k (t : ℝ) := S.q (S.H t.toNNReal ω)
      let τ (n : ℕ) := epoch S n ω
      let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
      let C (t : ℝ≥0) := ∑' n, if τ n ≤ t then B n ω else 0
      have hk : Measurable k := hEnv.1
      have hk' : ∀ t, a ≤ k t ∧ k t ≤ c := fun t => hkBound (S.H t.toNNReal ω)
      have hloc : LocallyIntegrable k volume := by
        apply locallyIntegrable_iff.mpr
        intro A hA
        haveI : IsFiniteMeasure (volume.restrict A) := ⟨by
          rw [Measure.restrict_apply_univ]
          exact hA.measure_lt_top⟩
        exact Integrable.of_bound hk.aestronglyMeasurable c (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hk' t).1)]
          exact (hk' t).2)
      have hBound (t : ℝ≥0) : ENNReal.ofReal (R t ω) ≤ C t := by
        by_cases ht : C t = ⊤
        · rw [ht]; exact le_top
        have H' : (R t ω) ≤ (C t).toReal := by
          change sSup ((fun u => Y u ω) '' Icc 0 t) ≤ _
          have hne : ((fun u => Y u ω) '' Icc (0:ℝ≥0) t).Nonempty :=
            (nonempty_Icc.mpr bot_le).image _
          apply csSup_le hne
          rintro z ⟨u,hu,rfl⟩
          have HH := ENNReal.toReal_mono ht (hEnv.2.2 t u hu.2)
          rw [ENNReal.toReal_ofReal (abs_nonneg _)] at HH
          exact (by simp [Y,ho]; exact neg_le_abs (S.X u ω) : Y u ω ≤ |S.X u ω|).trans HH
        exact (ENNReal.ofReal_le_ofReal H').trans_eq (ENNReal.ofReal_toReal ht)
      have hb (t : ℝ≥0) :
          ENNReal.ofReal (R t ω) ≤ ENNReal.ofReal 0+C t+ENNReal.ofReal 0 := by
        simpa using hBound t
      have H' := Mata2024.Bridges.discountedRegulatorsFromSegmentBounds k hk hloc a c 0 ha hk'
        (fun t => R t ω) (fun _ => 0) (hR ω).1 ((hR ω).2.1 0).2 (hR ω).2.2
        monotone_const le_rfl (fun _ => continuousWithinAt_const) τ (fun n => B n ω) hb
      have hZero : (∫⁻ t, ENNReal.ofReal (D t) ∂Noba2021.pathMeasure (fun _ => 0)) = 0 := by
        rw [Mata2024.Bridges.discountStieltjes k hk hloc a c ha hk' (fun _ => 0)
          monotone_const le_rfl (fun _ => continuousWithinAt_const)]
        simp
      have hClip := Mata2024.Bridges.regulatorPathDiscountClip (fun t => R t ω)
        (hR ω).1 ((hR ω).2.1 0).2 (hR ω).2.2 (ENNReal.ofReal ∘ D)
      change (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => R u ω)) =
        ∫⁻ t, ENNReal.ofReal (D t) ∂Noba2021.pathMeasure (fun u => R u ω) at hClip
      rw [hClip]
      change (∫⁻ t, ENNReal.ofReal (D t) ∂Noba2021.pathMeasure (fun u => R u ω)) ≤
        ENNReal.ofReal 0+(∑' n, ENNReal.ofReal (D (τ n : ℝ))*B n ω)+
          (∫⁻ t, ENNReal.ofReal (D t) ∂Noba2021.pathMeasure (fun _ => 0)) at H'
      rw [hZero,ENNReal.ofReal_zero,zero_add,add_zero] at H'
      exact H'.trans (ENNReal.tsum_le_tsum (fun n =>
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hEnv.2.1 (τ n))) le_rfl))
    exact (lintegral_mono_ae H).trans_lt hF
  refine ⟨π,fun _ _ => rfl,fun x hx => ⟨hπ,?_,hrFin⟩⟩
  filter_upwards [hZX] with ω hω
  intro t
  have h := ((hR ω).2.1 t).1
  change -Z t ω ≤ R t ω at h
  change 0 ≤ x+S.X t ω-0+R t ω
  linarith [hω t]
