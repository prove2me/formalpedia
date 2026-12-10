-- Prove2me | solution 1 for Mata2024.Bridges.lowerRegularRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:32:40.89748+00:00
-- url     : https://prove2.me/submissions/0e5c782e-ca90-494f-8423-f4aa8e8423fc

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Mathlib
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_1e.hex_17.Thm_Noba2021_Bridges_finiteStoppingEventMeasurable
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false


-- PROVE2ME TARGET PREAMBLE END

private theorem lowerEvent :
    ∃ E : Set (ℝ≥0 → ℝ), MeasurableSet E ∧
      ∀ Y : ℝ≥0 → ℝ,
      (∀ t, ContinuousWithinAt Y (Ici t) t) →
      (Y ∈ E ↔ firstBelow (fun t (_ : Unit) => Y t) 0 () = 0) := by
  let G (p : ℝ≥0 → ℝ) :=
    ∀ r : ℚ, 0 < Real.toNNReal r → ∃ q : ℚ, 0 < Real.toNNReal q ∧
      Real.toNNReal q < Real.toNNReal r ∧ 0 < p (Real.toNNReal q)
  have hm (v : ℝ) : MeasurableSet {p : ℝ≥0 → ℝ | G (fun t => v*p t)} := by
    have H : {p : ℝ≥0 → ℝ | G (fun t => v*p t)} =
        ⋂ r : ℚ, ⋃ q : ℚ, {p : ℝ≥0 → ℝ | 0 < Real.toNNReal r →
          0 < Real.toNNReal q ∧ Real.toNNReal q < Real.toNNReal r ∧
            0 < v*p (Real.toNNReal q)} := by
      ext p
      simp only [mem_setOf_eq,mem_iInter,mem_iUnion,G]
      constructor
      · intro h r
        by_cases hr : 0 < Real.toNNReal (r:ℝ)
        · exact (h r hr).imp (fun _ hw _ => hw)
        · exact ⟨0,fun h => (hr h).elim⟩
      · intro h r hr
        exact (h r).imp (fun _ hw => hw hr)
    rw [H]
    apply MeasurableSet.iInter
    intro r
    apply MeasurableSet.iUnion
    intro q
    by_cases hr : 0 < Real.toNNReal (r:ℝ)
    · simp only [hr,true_implies]
      exact MeasurableSet.inter (MeasurableSet.const _)
        ((MeasurableSet.const _).inter (measurableSet_lt measurable_const
          (measurable_const.mul (measurable_pi_apply _))))
    · simp [hr]
  let E := {p : ℝ≥0 → ℝ | G (fun t => -p t)}
  have hE : MeasurableSet E := by
    convert hm (-1) using 1
    ext p
    simp only [mem_setOf_eq,neg_one_mul,E]
  have he (Y : ℝ≥0 → ℝ) (hR : ∀ t, ContinuousWithinAt Y (Ici t) t) :
      G Y ↔ firstAbove (fun t (_ : Unit) => Y t) 0 () = 0 := by
    let T := firstAbove (fun t (_ : Unit) => Y t) 0 ()
    have hq (r : ℚ) : T < (Real.toNNReal r : WithTop ℝ≥0) ↔
        ∃ q : ℚ, 0 < Real.toNNReal q ∧ Real.toNNReal q < Real.toNNReal r ∧
          0 < Y (Real.toNNReal q) := by
      simpa only [WithTop.coe_lt_coe] using
        Noba2021.Bridges.rationalStrictCrossing Y 0 (Real.toNNReal r) hR
    constructor
    · intro h
      by_contra ht
      have hh : (0:WithTop ℝ≥0) < T := bot_lt_iff_ne_bot.mpr ht
      obtain ⟨s,hs0,hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ (s:WithTop ℝ≥0) ≤ T := by
        cases hT : T with
        | top => exact ⟨1,by norm_num,le_top⟩
        | coe s =>
          have hv : (0:WithTop ℝ≥0) < (s:WithTop ℝ≥0) := by simpa [hT] using hh
          exact ⟨s,WithTop.coe_lt_coe.mp hv,le_rfl⟩
      have hsr : 0 < (s:ℝ) := s.coe_pos.mpr hs0
      obtain ⟨r,hr₀,hr₁⟩ := exists_rat_btwn hsr
      have hrr : Real.toNNReal r < s := by
        exact_mod_cast (show (Real.toNNReal r : ℝ) < (s:ℝ) by rwa [Real.coe_toNNReal _ hr₀.le])
      exact ((hq r).mpr (h r (Real.toNNReal_pos.mpr hr₀))).not_ge
        ((WithTop.coe_le_coe.mpr hrr.le).trans hs)
    · intro ht r hr
      apply (hq r).mp
      rw [show T = 0 from ht]
      exact_mod_cast hr
  refine ⟨E,hE,fun Y hR => ?_⟩
  have hn : firstAbove (fun t (_ : Unit) => -Y t) 0 () =
      firstBelow (fun t (_ : Unit) => Y t) 0 () := by
    unfold firstAbove firstBelow
    congr 1
    ext t
    simp only [mem_setOf_eq,neg_pos]
  change G (fun t => -Y t) ↔ _
  rw [he (fun t => -Y t) (fun t => (hR t).neg),hn]

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (s : Ω → ℝ≥0) (hs : ∀ ω, τ ω ≠ ⊤ → τ ω = (s ω:WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      let Y (u : ℝ≥0) (_ : Unit) := M.X (s ω+u) ω-M.X (s ω) ω
      firstBelow Y 0 () = 0 := by
  obtain ⟨E,hEm,hE⟩ := lowerEvent
  let G (ω : Ω) (u : ℝ≥0) := M.X (s ω+u) ω-M.X (s ω) ω
  let X (ω : Ω) (u : ℝ≥0) := M.X u ω
  let S := {ω | τ ω ≠ ⊤}
  let μ := P.restrict S
  let I (_ : Ω) : ℝ := 0
  let J (ω : Ω) := (I ω,G ω)
  have hSm := Noba2021.Bridges.finiteStoppingEventMeasurable F τ hτ
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hX : ∀ᵐ ω ∂P, X ω ∈ E := by
    filter_upwards [M.levy.cadlag_ae,hB] with ω hω hEω
    apply (hE (X ω) (fun u => (hω u).1)).mpr
    change firstBelow (fun t (_ : Unit) => M.X t ω) 0 () = 0
    convert hEω using 1 <;> rfl
  have hEzero : (P.map X) Eᶜ = 0 := by
    rw [Measure.map_apply hmX hEm.compl]
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact hX.mono (fun _ hw hw' => hw' hw)
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F M.X M.levy M.natural
    τ hτ s (fun ω hw => hs ω (bne_iff_ne.mp hw)) ∅ (fun t =>
      (@MeasurableSet.empty Ω (F t)).inter (hτ t))
  have hS : {ω | (τ ω != ⊤) = true} = S := by
    ext ω
    exact bne_iff_ne
  rw [hS] at hLaw
  simp only [Set.indicator_empty] at hLaw
  change μ.map J = (μ.map I).prod (P.map X) at hLaw
  have hG : ∀ᵐ ω ∂μ, G ω ∈ E := by
    by_cases hJ : AEMeasurable J μ
    · have hmeasure := congrArg (fun m : Measure (ℝ × (ℝ≥0 → ℝ)) => m (univ ×ˢ Eᶜ)) hLaw
      rw [Measure.map_apply_of_aemeasurable hJ (MeasurableSet.univ.prod hEm.compl),
        Measure.prod_prod,hEzero,mul_zero] at hmeasure
      exact (measure_eq_zero_iff_ae_notMem.mp hmeasure).mono (fun ω hw => by
        by_contra hn
        exact hw ⟨mem_univ _,hn⟩)
    · rw [Measure.map_of_not_aemeasurable hJ] at hLaw
      have hh := congrArg (fun m : Measure (ℝ × (ℝ≥0 → ℝ)) => m (univ ×ˢ univ)) hLaw
      have hI : μ.map I univ = μ univ := Measure.map_apply measurable_const MeasurableSet.univ
      have hXall : P.map X univ = 1 := by rw [Measure.map_apply hmX MeasurableSet.univ,preimage_univ,measure_univ]
      rw [Measure.coe_zero,Pi.zero_apply,Measure.prod_prod,hI,hXall,mul_one] at hh
      have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp hh.symm
      simp [hμ]
  have hG' := (ae_restrict_iff' hSm).mp hG
  filter_upwards [hG',M.levy.cadlag_ae] with ω ho hω hf
  have hr (t : ℝ≥0) : ContinuousWithinAt (G ω) (Ici t) t := by
    have hc : ContinuousWithinAt (fun u : ℝ≥0 => s ω+u) (Ici t) t :=
      continuousWithinAt_const.add continuousWithinAt_id
    have hmap : MapsTo (fun u : ℝ≥0 => s ω+u) (Ici t) (Ici (s ω+t)) :=
      fun u hu => show s ω+t ≤ s ω+u from add_le_add le_rfl hu
    exact (((hω (s ω+t)).1).comp hc hmap).sub continuousWithinAt_const
  exact (hE (G ω) hr).mp (ho hf)
