-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertUnnormalisedFiniteIntensityLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:13:23.735793+00:00
-- url     : https://prove2.me/submissions/d636bdf5-7e7f-48b3-a17f-c465b14b37e4

import Theorems.hex_56.hex_eb.Thm_Kyprianou_Ch06_WorkerA_bertFinitePositiveIntensityNormalisation
import Theorems.hex_6c.hex_6d.Thm_Kyprianou_Ch06_WorkerA_bertSignedFiniteIntensityLower
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Signed finite jump lower estimate written directly in intensity units. -/
theorem solution (mu nu : Measure Real) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hm : ∀ᵐ x ∂mu, 0 < x) (hn : ∀ᵐ x ∂nu, 0 < x)
    (a b : Real) (hb : 0 < b) :
    (1-Real.exp (-(mu.real (Ici a)))) *
      (1-(∫⁻ u, ENNReal.ofReal (min b u) ∂nu).toReal / b) ≤
    (KSATSingleFlip.Connect.compoundPoisson (mu + nu.map (fun x : Real => -x))).real
      (Ici (a-b)) := by
  obtain ⟨r,F,hF,hFp,hr,hmF⟩ :=
    Kyprianou.Ch06.WorkerA.bertFinitePositiveIntensityNormalisation mu hm
  obtain ⟨s,G,hG,hGp,hs,hnG⟩ :=
    Kyprianou.Ch06.WorkerA.bertFinitePositiveIntensityNormalisation nu hn
  letI := hF
  letI := hG
  have h := Kyprianou.Ch06.WorkerA.bertSignedFiniteIntensityLower F G
    (hFp.mono fun _ h => h.le) (hGp.mono fun _ h => h.le) r s a b hb
  rw [hmF,hnG,lintegral_smul_measure,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]
  rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]
  simpa [measureReal_def] using h
