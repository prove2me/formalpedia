-- Prove2me | solution 1 for CalibMechDesign.existsPosteriorMap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:03:21.631796+00:00
-- url     : https://prove2.me/submissions/31bb9181-e1ab-4998-91da-7b03bc46c823

import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

open MeasureTheory CalibMechDesign Finset
open scoped ENNReal

theorem solution {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (π : Ω → unitInterval → X)
    (hπ : ∀ ω, Measurable (π ω)) : ∃ T, IsPosteriorMap p π T := by
  classical
  let m (i : Ω) := ENNReal.ofReal (p i) • (volume : Measure unitInterval).map (π i)
  let τ := ∑ i, m i
  have (i : Ω) : IsFiniteMeasure (m i) := by
    constructor
    simp [m, Measure.map_apply (hπ i) MeasurableSet.univ]
  have (s : Finset Ω) : IsFiniteMeasure (∑ i ∈ s, m i) := by infer_instance
  have : IsFiniteMeasure τ := by dsimp [τ]; infer_instance
  let r (i : Ω) := (m i).rnDeriv τ
  have hfin (i) : ∀ᵐ x ∂τ, r i x ≠ ⊤ := ((m i).rnDeriv_lt_top τ).mono fun _ h => h.ne
  have hadd (s : Finset Ω) : ∀ᵐ x ∂τ, (∑ i ∈ s, m i).rnDeriv τ x = ∑ i ∈ s, r i x := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Measure.rnDeriv_zero τ] with x hx
      simpa using hx
    | insert i s hi ih =>
      filter_upwards [ih, Measure.rnDeriv_add (m i) (∑ j ∈ s, m j) τ] with x hx hx'
      simpa [sum_insert hi, r, hx] using hx'
  have hv : ∀ᵐ x ∂τ, (fun i => (r i x).toReal) ∈ stdSimplex ℝ Ω := by
    filter_upwards [hadd univ, τ.rnDeriv_self, ae_all_iff.mpr hfin] with x hs hu hf
    refine ⟨fun i => ENNReal.toReal_nonneg, ?_⟩
    rw [← ENNReal.toReal_sum (fun i _ => hf i), ← hs]
    change (τ.rnDeriv τ x).toReal = 1
    simp [hu]
  let v (x : X) (i : Ω) := (r i x).toReal
  have hvm : Measurable v := measurable_pi_lambda _ fun i => ((m i).measurable_rnDeriv τ).ennreal_toReal
  let T (x : X) : Belief Ω := if h : v x ∈ stdSimplex ℝ Ω then ⟨v x,h⟩ else ⟨p,hp⟩
  have hTm : Measurable T := by
    apply Measurable.subtype_mk
    have heq : (fun x => (T x).val) = Set.piecewise {x | v x ∈ stdSimplex ℝ Ω} v (fun _ => p) := by
      funext x
      by_cases h : v x ∈ stdSimplex ℝ Ω <;> simp [T,Set.piecewise,h]
    change Measurable (fun x => (T x).val)
    rw [heq]
    exact hvm.piecewise (hvm (isClosed_stdSimplex ℝ Ω).measurableSet) measurable_const
  refine ⟨T,hTm,?_⟩
  intro i B hB
  have habs : m i ≪ τ := Measure.absolutelyContinuous_of_le (Finset.single_le_sum (fun j _ => bot_le) (mem_univ i))
  change _ = ∫⁻ x in B, ENNReal.ofReal ((T x).val i) ∂τ
  calc
    _ = m i B := by simp [m,Measure.map_apply (hπ i) hB]
    _ = ∫⁻ x in B, r i x ∂τ := (Measure.setLIntegral_rnDeriv habs B).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hv,ae_restrict_of_ae (hfin i)] with x hx hx'
      change v x ∈ stdSimplex ℝ Ω at hx
      simp [T,hx,v,ENNReal.ofReal_toReal hx']
