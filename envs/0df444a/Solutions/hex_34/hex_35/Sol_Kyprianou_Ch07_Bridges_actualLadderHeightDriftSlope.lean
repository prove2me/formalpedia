-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.actualLadderHeightDriftSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:09:45.994276+00:00
-- url     : https://prove2.me/submissions/30f6b60c-4ffd-4a0c-9b15-decde0e5d256

import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (kappa : Complex → Complex → Complex)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet eta d Pi Phi)
    (hKappa : ∀ (a b : Complex), 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := Kyprianou.Ch06.inverseLocalTime L t w
        if tau = ⊤ then (0 : Complex) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
            b * (↑(Kyprianou.Ch06.runningMaximum X (tau.untopD 0) w) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) * kappa a b))
    (hReal : ∀ (t : NNReal) (q : Real), 0 ≤ q →
      (∫ w, let tau := Kyprianou.Ch06.inverseLocalTime L t w
        if tau = ⊤ then (0 : Real) else Real.exp
          (-q * Kyprianou.Ch06.runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(t : Real) * Phi q)) :
    (∀ q : Real, 0 ≤ q → (kappa 0 (q : Complex)).re = Phi q) ∧
    Tendsto (fun q : Real => (kappa 0 (q : Complex)).re / q) atTop (nhds d) ∧
    ((∃ a : Real, 0 < a ∧
      Tendsto (fun q : Real => (kappa 0 (q : Complex)).re / q) atTop (nhds a)) ↔
      0 < d) := by
  have hc := Kyprianou.Ch06.actualKilledHeightComplexLawRealRay P X L (kappa 0)
    (by
      intro t beta hb
      simpa only [neg_zero, zero_mul, zero_sub, neg_mul] using hKappa 0 beta (by simp) hb t)
  have he (q : Real) (hq : 0 ≤ q) : (kappa 0 (q : Complex)).re = Phi q := by
    have h := (hc q hq).2 (1 : NNReal)
    rw [hReal 1 q hq] at h
    have hex := Real.exp_injective h
    simpa using hex.symm
  have hs := Kyprianou.Ch05.killedLaplaceExponentSlopeLimitV1 eta d Pi Phi hT
  have hl : Tendsto (fun q : Real => (kappa 0 (q : Complex)).re / q)
      atTop (nhds d) := by
    apply hs.congr'
    filter_upwards [eventually_ge_atTop (0 : Real)] with q hq
    rw [he q hq]
  refine ⟨he, hl, ?_⟩
  constructor
  · rintro ⟨a, ha, hlim⟩
    have heq : a = d := tendsto_nhds_unique hlim hl
    simpa [heq] using ha
  · intro hd
    exact ⟨d, hd, hl⟩
