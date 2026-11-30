-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.positiveFiniteActivityDriverMarginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:20:54.062686+00:00
-- url     : https://prove2.me/submissions/624f4b00-dfaa-4819-b369-45165794dff5

import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_f9.hex_e2.Thm_levy_foundations_compoundPoissonDriverExists
import Theorems.hex_19.hex_46.Thm_levy_foundations_compoundPoissonCharFunEqTripleExponent
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open ProbabilityTheory Complex
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hFinite : nu Set.univ < ⊤)
    (hPositive : 0 < nu Set.univ) :
    ∃ (Lambda : Type) (m : MeasurableSpace Lambda),
      letI : MeasurableSpace Lambda := m
      ∃ (Q : Measure Lambda) (hQ : IsProbabilityMeasure Q)
        (r : NNReal) (F : Measure Real) (tau Y : Nat → Lambda → Real),
        IsProbabilityMeasure F ∧ 0 < r ∧ F {0} = 0 ∧
        LevyFoundations.IsCompoundPoissonDriver tau Y r F Q ∧
        ∀ t : NNReal, P.map (X t) =
          Q.map (LevyFoundations.compoundPoisson 0 tau Y (t : Real)) := by
  obtain ⟨T,hb,hsigma,hnu,hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  let r : NNReal := (nu Set.univ).toNNReal
  have hrcoe : (r : ENNReal) = nu Set.univ := ENNReal.coe_toNNReal (ne_of_lt hFinite)
  have hr : 0 < r := ENNReal.toNNReal_pos (ne_of_gt hPositive) (ne_of_lt hFinite)
  let F : Measure Real := (r : ENNReal)⁻¹ • nu
  have hF : IsProbabilityMeasure F := ⟨by
    simp [F, Measure.smul_apply, ← hrcoe, ENNReal.inv_mul_cancel, ne_of_gt hr]⟩
  letI : IsProbabilityMeasure F := hF
  have hs : nu = (r : ENNReal) • F := by
    change nu = (r : ENNReal) • ((r : ENNReal)⁻¹ • nu)
    rw [smul_smul, ENNReal.mul_inv_cancel (by simpa using ne_of_gt hr) (by simp), one_smul]
  have hzero : F {0} = 0 := by simp [F, Measure.smul_apply, hTriplet.1]
  have hlevy : LevyFoundations.isLevyMeasure ((r : ENNReal) • F) := by
    rw [← hs]
    exact ProbabilityTheory.IsLevyMeasure.isLevyMeasure_iff.mpr ⟨hTriplet.1,hTriplet.2.1⟩
  obtain ⟨Lambda,m,Q,tau,Y,hQ,hd⟩ := levy_foundations_compoundPoissonDriverExists r hr F
  letI : MeasurableSpace Lambda := m
  letI : IsProbabilityMeasure Q := hQ
  refine ⟨Lambda,m,Q,hQ,r,F,tau,Y,hF,hr,hzero,hd,?_⟩
  intro t
  letI : IsProbabilityMeasure (P.map (X t)) := Measure.isProbabilityMeasure_map (hX.1 t).aemeasurable
  apply Measure.ext_of_charFun
  funext xi
  rw [hchar t xi, levy_foundations_compoundPoissonCharFunEqTripleExponent hd hr 0 t hlevy xi]
  congr 1
  simp only [Kyprianou.Ch01.levyTripleExponent, LevyFoundations.exponent,
    LevyFoundations.compoundPoissonTripleGivenLevyMeasure,
    LevyFoundations.compensatedIntegrand, ProbabilityTheory.levyCompensatedIntegrand]
  rw [hb,hsigma,hnu,← hs,hBV.1]
  have hset : {x : Real | |x| < 1} = Set.Ioo (-1 : Real) 1 := by
    ext x
    simp [abs_lt]
  have hD : b = ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu := sub_eq_zero.mp hDrift
  rw [hset,hD]
  simp
  push_cast
  ring
  exact Or.inl True.intro
