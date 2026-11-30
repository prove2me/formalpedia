-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissibleSignedConeRepresentationFullDampedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:53:07.006532+00:00
-- url     : https://prove2.me/submissions/994ba81c-301b-46bc-9ad0-bf3bb791a843

import Theorems.hex_c1.hex_97.Thm_Kyprianou_Ch06_Bridges_admissibleConeCompactLimitV2
import Theorems.hex_82.hex_c5.Thm_Kyprianou_Ch06_Bridges_admissibleConeCompactNoEscapeV2
import Theorems.hex_2d.hex_62.Thm_Kyprianou_Ch06_Bridges_admissibleConeRecoverDampedV2
import Theorems.hex_6a.hex_73.Thm_Kyprianou_Ch06_Bridges_coneDampedRepresentationClosedHalfPlaneV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution (positive : Bool) (mu : Measure (NNReal × Real))
    (h : IsAdmissibleWienerHopfFactor positive mu) :
    ∃ (d b : Real) (J : Measure (NNReal × Real)),
      0 ≤ d ∧ 0 ≤ b ∧ J {(0,0)} = 0 ∧
      J {z | if positive then z.2 < 0 else 0 < z.2} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex))-1) J) ∧
      (∀ s : Real, 0 ≤ s →
        (∫ z, Real.exp (-s*(z.1 : Real)) ∂mu) ≤ Real.exp (-s*d)) ∧
      (∀ s : Real, 0 ≤ s →
        (∫ z, Real.exp (-s*|z.2|) ∂mu) ≤ Real.exp (-s*b)) ∧
      (∀ v t : Real,
        (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
          Complex.exp (Complex.I * (↑(v*d+t*(if positive then b else -b)) : Complex) +
            ∫ z, Complex.exp (Complex.I *
              (↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J)) ∧
      (∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
        Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1) J ∧
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-c*(b : Complex) +
          ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J)) := by
  classical
  letI : IsProbabilityMeasure mu := h.1
  obtain ⟨lam,hgraph,htransform⟩ := Bridges.admissibleConeCompactLimitV2 positive mu h
  have hz := Bridges.admissibleConeCompactNoEscapeV2 mu lam hgraph htransform
  have hpos : ∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
      0 < (q.1 : Real) ∧ 0 < (q.2.1 : Real) := by
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro q hq
    change ¬ (0 < (q.1 : Real) ∧ 0 < (q.2.1 : Real)) at hq
    change (q.1 : Real) = 0 ∨ (q.2.1 : Real) = 0
    by_contra! hn
    exact hq ⟨lt_of_le_of_ne q.1.2.1 (Ne.symm hn.1),
      lt_of_le_of_ne q.2.1.2.1 (Ne.symm hn.2)⟩
  obtain ⟨d,b,J,hd,hb,hJ0,hJsign,hJi,hrep⟩ :=
    Bridges.admissibleConeRecoverDampedV2 positive mu lam hgraph hpos htransform
  obtain ⟨hClosed,hLt,hLx⟩ :=
    Bridges.coneDampedRepresentationClosedHalfPlaneV2 mu J d b hd hb hJi hrep
  have hm : ∀ᵐ z ∂mu, if positive then 0 ≤ z.2 else z.2 ≤ 0 := by
    apply ae_iff.mpr
    have hs : MeasurableSet {z : NNReal × Real | if positive then 0 ≤ z.2 else z.2 ≤ 0} := by
      cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        exact measurableSet_le (by fun_prop) (by fun_prop)
    rw [show {z : NNReal × Real | ¬ (if positive then 0 ≤ z.2 else z.2 ≤ 0)} =
      {z | if positive then 0 ≤ z.2 else z.2 ≤ 0}ᶜ from rfl,
      measure_compl hs (measure_ne_top _ _),measure_univ,h.2.1,tsub_self]
  have hj : ∀ᵐ z ∂J, if positive then 0 ≤ z.2 else z.2 ≤ 0 := by
    apply ae_iff.mpr
    cases positive
    · simpa only [Bool.false_eq_true,if_false,not_le] using hJsign
    · simpa only [if_true,not_le] using hJsign
  let e : Real := if positive then 1 else -1
  have hE (v t : Real) (z : NNReal × Real)
      (hz : if positive then 0 ≤ z.2 else z.2 ≤ 0) :
      Complex.exp (-(-Complex.I*(v : Complex))*(↑(z.1 : Real) : Complex)-
        (-Complex.I*(↑(e*t) : Complex))*(↑(|z.2| : Real) : Complex)) =
      Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) := by
    congr 1
    cases positive
    · simp only [Bool.false_eq_true,if_false] at hz
      simp only [e,Bool.false_eq_true,if_false,abs_of_nonpos hz]
      push_cast
      ring
    · simp only [if_true] at hz
      simp only [e,if_true,abs_of_nonneg hz]
      push_cast
      ring
  have hDrift (v t : Real) :
      -(-Complex.I*(v : Complex))*(d : Complex)-
        (-Complex.I*(↑(e*t) : Complex))*(b : Complex) =
      Complex.I*(↑(v*d+t*(if positive then b else -b)) : Complex) := by
    cases positive <;> simp [e] <;> push_cast <;> ring
  have hparams (v t : Real) :
      0 ≤ (-Complex.I*(v : Complex)).re ∧
      0 ≤ (-Complex.I*(↑(e*t) : Complex)).re := by
    constructor <;> simp [Complex.mul_re,Complex.neg_re,Complex.neg_im]
  refine ⟨d,b,J,hd,hb,hJ0,hJsign,hJi,?_,hLt,hLx,?_,hClosed⟩
  · intro v t
    obtain ⟨hi,hr⟩ := hClosed (-Complex.I*(v : Complex))
      (-Complex.I*(↑(e*t) : Complex)) (hparams v t).1 (hparams v t).2
    apply hi.congr
    filter_upwards [hj] with z hz
    rw [hE v t z hz]
  · intro v t
    obtain ⟨hi,hr⟩ := hClosed (-Complex.I*(v : Complex))
      (-Complex.I*(↑(e*t) : Complex)) (hparams v t).1 (hparams v t).2
    have hm' : (∫ z, Complex.exp (-(-Complex.I*(v : Complex))*(↑(z.1 : Real) : Complex)-
        (-Complex.I*(↑(e*t) : Complex))*(↑(|z.2| : Real) : Complex)) ∂mu) =
        ∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu := by
      apply integral_congr_ae
      filter_upwards [hm] with z hz
      exact hE v t z hz
    have hj' : (∫ z, Complex.exp (-(-Complex.I*(v : Complex))*(↑(z.1 : Real) : Complex)-
        (-Complex.I*(↑(e*t) : Complex))*(↑(|z.2| : Real) : Complex))-1 ∂J) =
        ∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J := by
      apply integral_congr_ae
      filter_upwards [hj] with z hz
      rw [hE v t z hz]
    rw [hm',hj',hDrift] at hr
    exact hr
