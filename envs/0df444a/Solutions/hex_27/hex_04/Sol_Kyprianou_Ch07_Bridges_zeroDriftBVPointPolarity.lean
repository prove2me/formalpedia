-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.zeroDriftBVPointPolarity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:08:08.530126+00:00
-- url     : https://prove2.me/submissions/76916bb0-28c7-46e9-ae6f-646301b45e14

import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_0d.hex_88.Thm_Kyprianou_Ch05_exercise59ZeroDriftPolarPoints
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (b : Real) (v : NNReal) (nu : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b v nu)
    (hv : v = 0)
    (hBV : (∫⁻ z in {z : Real | |z| < 1}, ENNReal.ofReal |z| ∂nu) < ⊤)
    (hd : b - ∫ z in {z : Real | |z| < 1}, z ∂nu = 0)
    (hInf : nu Set.univ = ⊤) :
    ∀ x : Real, P {w | ∃ t : NNReal, 0 < t ∧ X t w = x} = 0 := by
  obtain ⟨Y, hY, hm, hEq⟩ :=
    Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
  obtain ⟨T, hb, hs, hn, hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b v nu hX.1 hT
  have hcharY (t : NNReal) (xi : Real) : charFun (P.map (Y t)) xi =
      Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    have he : Y t =ᵐ[P] X t := by
      filter_upwards [hEq] with w hw
      exact hw t
    rw [Measure.map_congr he, hchar t xi]
  have hset : {z : Real | |z| < 1} = Ioo (-1 : Real) 1 := by
    ext z
    simp [abs_lt]
  have hB : T.gaussianVariance = 0 ∧
      (∫⁻ z in Ioo (-1 : Real) 1, ENNReal.ofReal |z| ∂T.levyMeasure) < ⊤ := by
    rw [hs, hn, ← hset]
    exact ⟨hv, hBV⟩
  have hD : T.drift - ∫ z in Ioo (-1 : Real) 1, z ∂T.levyMeasure = 0 := by
    rw [hb, hn, ← hset]
    exact hd
  have hI : T.levyMeasure univ = ⊤ := by rw [hn]; exact hInf
  have hp := (Kyprianou.Ch05.exercise59ZeroDriftPolarPoints
    P Y hY T hcharY hB hD hI).1
  intro x
  have he : {w | ∃ t : NNReal, 0 < t ∧ X t w = x} =ᵐ[P]
      {w | ∃ t : NNReal, 0 < t ∧ Y t w = x} := by
    filter_upwards [hEq] with w hw
    change (∃ t : NNReal, 0 < t ∧ X t w = x) =
      (∃ t : NNReal, 0 < t ∧ Y t w = x)
    simp only [hw]
  rw [measure_congr he, hp x]
