-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.appellOptimalFromSigns
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:25:47.394913+00:00
-- url     : https://prove2.me/submissions/663d0045-6942-42e4-aa6a-b2d51c9f1963

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_d7.hex_b0.Thm_Kyprianou_Ch09_AppellLane_sourceWeakPassageAdmissibleStop
import Theorems.hex_ba.hex_1c.Thm_Kyprianou_Ch09_AppellLane_weakPassageExponentialSupRestart
import Theorems.hex_07.hex_1c.Thm_Kyprianou_Ch09_AppellLane_appellShiftedMeanValueAE
import Theorems.hex_6b.hex_44.Thm_Kyprianou_Ch09_AppellLane_appellStoppedUpperBound
import Theorems.hex_a9.hex_db.Thm_Kyprianou_Ch09_AppellLane_powerStoppingEnvelope
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- Source Novikov--Shiryaev verification for any Appell family with the
established cutoff sign and monotonicity, including a zero cutoff. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hq : 0 < q) (hExp : ExponentialHorizon ν q e)
    (hY : AEMeasurable (expMaximum X e) (P.prod ν))
    (hY0 : ∀ᵐ p ∂(P.prod ν), 0 ≤ expMaximum X e p)
    (Q : ℕ → Polynomial ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hQ : AppellPolynomialFamily (P.prod ν) (expMaximum X e) n Q) (z : ℝ) (hz : 0 ≤ z)
    (hbelow : ∀ u, 0 ≤ u → u < z → (Q n).eval u ≤ 0)
    (habove : ∀ u, z ≤ u → 0 ≤ (Q n).eval u)
    (hinc : MonotoneOn (Q n).eval (Ici z)) :
    ∀ x : ℝ,
      let τ := firstWeakAbove (fun t w => x + X t w) z
      (∀ σ, AdmissibleStop F σ →
        Integrable (stoppedGain X (powerGain n) q x (fun _ => 0) σ) P ∧
        (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) σ w ∂P) ≤
          appellCandidateValue P ν X e (Q n) z x) ∧
      AdmissibleStop F τ ∧
      optionValue P F X (powerGain n) q x (fun _ => 0) =
        appellCandidateValue P ν X e (Q n) z x ∧
      optionValue P F X (powerGain n) q x (fun _ => 0) =
        (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) := by
  intro x τ
  let Y := expMaximum X e
  let μ := P.prod ν
  let f := (Q n).eval
  have hfm : Measurable f := (Q n).continuous.measurable
  let hmean := Kyprianou.Ch09.AppellLane.appellShiftedMeanValueAE μ Y n Q hn hY0 hQ
  have hUpper (σ : Ω → WithTop ℝ≥0) (hσ : AdmissibleStop F σ) :=
    Kyprianou.Ch09.AppellLane.appellStoppedUpperBound P ν F X e q hX hq hExp hY hY0
      (Q n) n hn z x hbelow habove hinc hmean σ hσ
  have hτeq : τ = firstWeakAbove X (z-x) := by
    funext w
    unfold τ firstWeakAbove
    congr 1
    ext t
    simp only [mem_setOf_eq, sub_le_iff_le_add']
  have hτ : AdmissibleStop F τ := hτeq ▸
    (Kyprianou.Ch09.AppellLane.sourceWeakPassageAdmissibleStop P F X hX (z-x))
  let g := fun y : ℝ => if z ≤ x + y then f (x + y) else 0
  have hg : Measurable g := (hfm.comp (measurable_const.add measurable_id)).ite
    (measurableSet_le measurable_const (measurable_const.add measurable_id)) measurable_const
  have hgi : Integrable (fun p => g (Y p)) μ :=
    (hmean x).1.mono (hg.comp_aemeasurable hY).aestronglyMeasurable
      (Eventually.of_forall fun p => by by_cases h : z ≤ x + Y p <;> simp [g,h,f])
  have hHit := Kyprianou.Ch09.AppellLane.weakPassageExponentialSupRestart
    P ν F X e q hX hq hExp hY z x f hfm hgi
  change (∫ w, match τ w with
    | ⊤ => (0 : ℝ)
    | (t : ℝ≥0) => Real.exp (-q * (t : ℝ)) *
      (∫ p, (Q n).eval ((x + X t w) + Y p) ∂μ) ∂P) =
    appellCandidateValue P ν X e (Q n) z x at hHit
  have hHit' : (∫ w, match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ)) * (x + X t w) ^ n ∂P) =
      appellCandidateValue P ν X e (Q n) z x := by
    refine Eq.trans ?_ hHit
    apply integral_congr_ae
    refine Eventually.of_forall ?_
    intro w
    dsimp only
    split
    · rfl
    · rw [(hmean _).2]
  exact ⟨hUpper, Kyprianou.Ch09.AppellLane.powerStoppingEnvelope P ν F X e n (Q n) q z x hz
    (hX.1.cadlag_ae.mono fun _ hw t => (hw t).1) hτ (fun σ hσ => (hUpper σ hσ).2) hHit'⟩
