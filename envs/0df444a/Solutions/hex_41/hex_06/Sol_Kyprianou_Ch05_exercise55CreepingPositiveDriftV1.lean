-- Prove2me | solution 1 for Kyprianou.Ch05.exercise55CreepingPositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:30:39.777866+00:00
-- url     : https://prove2.me/submissions/154e9ee2-8f43-46a8-832a-77561508d853

import Theorems.hex_ca.hex_ee.Thm_Kyprianou_Ch05_creepingDensityBoundaryPositiveDriftV1
import Theorems.hex_76.hex_8b.Thm_Kyprianou_Ch05_exponentialLifetimeMeasureV1
import Theorems.hex_b6.hex_c0.Thm_Kyprianou_Ch05_killedSubordinatorProductLifetimeV1
import Theorems.hex_5f.hex_44.Thm_Kyprianou_Ch05_leftLimitVersionLiftProductFstV1
import Theorems.hex_32.hex_82.Thm_Kyprianou_Ch05_killedPotentialProductDiscountTransferV1
import Theorems.hex_7e.hex_55.Thm_Kyprianou_Ch05_exponentialCreepingMomentProductTransferV1
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_a0.hex_0a.Thm_Kyprianou_Ch05_killedMarkedEventNullMeasurableV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hd : 0 < d) :
      ∀ alpha : Real, 0 ≤ alpha →
        ∃ ualpha : Real → Real,
          ContinuousOn ualpha (Set.Ioi (0 : Real)) ∧
          (∀ x : Real, 0 < x → 0 < ualpha x) ∧
          ((U alpha).restrict (Set.Ioi (0 : Real)) =
            ((volume : Measure Real).restrict (Set.Ioi (0 : Real))).withDensity
               (fun x : Real => ENNReal.ofReal (ualpha x))) ∧
          (∀ x : Real, 0 < x →
            exponentialCreepingMoment P Y death alpha x =
              d * ualpha x) ∧
          Tendsto ualpha
            (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (1 / d))  := by
  intro alpha ha
  by_cases hz : alpha = 0
  · subst alpha
    obtain ⟨u,hc,hp,hm,he,hl⟩ := creepingDensityBoundaryPositiveDriftV1
      P Y Yleft death 0 d Pi Phi hKilled hTriplet
      (fun t b hb => by simpa using hLaplaceLaw t b hb) hLeft hd U hPotential
    refine ⟨u,hc,hp,hm,?_,hl⟩
    intro x hx
    rw [← he x hx]
    classical
    unfold exponentialCreepingMoment creepingProbability
    let A : Set Omega := {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0}
    obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
    obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    have hA : NullMeasurableSet A P := by
      simpa [A,passageOvershoot,sub_eq_zero] using
        killedMarkedEventNullMeasurableV1 P Y death 0 hKilled T hTm hT E hEm hE
          x hx {x} (measurableSet_singleton x)
    change (∫ w, if w ∈ A then Real.exp (-0*(passageFiniteTime Y death x w : ℝ))
      else 0 ∂P) = (P A).toReal
    simp only [neg_zero,zero_mul,Real.exp_zero]
    rw [show (fun w => if w ∈ A then (1:ℝ) else 0) = A.indicator (fun _ => (1:ℝ)) from by
      funext w
      simp [Set.indicator_apply]]
    obtain ⟨B,hBA,hBm,hB⟩ := hA.exists_measurable_subset_ae_eq
    have hI : A.indicator (fun _ => (1:ℝ)) =ᵐ[P] B.indicator (fun _ => (1:ℝ)) := by
      filter_upwards [hB] with w hw
      change (w ∈ B) = (w ∈ A) at hw
      simp only [Set.indicator_apply,hw]
    rw [integral_congr_ae hI,integral_indicator hBm,← measure_congr hB]
    simp [Measure.real]
  · have ha' : 0 < alpha := lt_of_le_of_ne ha (Ne.symm hz)
    obtain ⟨Q,hQprob,hQ⟩ := exponentialLifetimeMeasureV1 alpha ha'
    letI : IsProbabilityMeasure Q := hQprob
    let R := P.prod Q
    let Z : NNReal → Omega × WithTop NNReal → ℝ := fun t w => Y t w.1
    let Zleft : NNReal → Omega × WithTop NNReal → ℝ := fun t w => Yleft t w.1
    let Ψ : ℝ → ℝ := fun b => alpha+Phi b
    have hR := killedSubordinatorProductLifetimeV1 P Y death 0 hKilled Q alpha ha' hQ
    have hL := leftLimitVersionLiftProductFstV1 P Q Y Yleft hLeft
    have hTrip : IsKilledLaplaceTriplet alpha d Pi Ψ := by
      refine ⟨ha,hTriplet.2.1,hTriplet.2.2.1,hTriplet.2.2.2.1,?_⟩
      intro b hb
      dsimp [Ψ]
      rw [hTriplet.2.2.2.2 b hb,zero_add,add_assoc]
    have hLaw (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
        (∫ w, Real.exp (-b * Z t w) ∂(R)) = Real.exp (-(t:ℝ)*(Ψ b-alpha)) := by
      have hmp : MeasurePreserving Prod.fst R P := measurePreserving_fst
      have hF : AEMeasurable (fun w => Real.exp (-b * Y t w)) P :=
        Real.measurable_exp.comp_aemeasurable
          ((Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1 t).const_mul (-b))
      change (∫ w, (fun v => Real.exp (-b * Y t v)) (Prod.fst w) ∂(R)) = _
      have hFm : AEStronglyMeasurable (fun v => Real.exp (-b * Y t v))
          (R.map Prod.fst) := by
        rw [hmp.map_eq]
        exact hF.aestronglyMeasurable
      calc
        _ = ∫ v, Real.exp (-b * Y t v) ∂(R.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hFm).symm
        _ = _ := by
          rw [hmp.map_eq,hLaplaceLaw t b hb]
          congr 1
          dsimp [Ψ]
          ring
    obtain ⟨V,hV⟩ := canonicalKilledPotentialFamilyV1 R Z Prod.snd alpha hR
    obtain ⟨u,hc,hp,hm,he,hl⟩ := creepingDensityBoundaryPositiveDriftV1
      R Z Zleft Prod.snd alpha d Pi Ψ hR hTrip hLaw hL hd V hV
    have hEq := killedPotentialProductDiscountTransferV1 P Y death hKilled Q alpha ha hQ U hPotential V hV
    rw [hEq] at hm
    refine ⟨u,hc,hp,hm,?_,hl⟩
    intro x hx
    rw [exponentialCreepingMomentProductTransferV1 P Y death hKilled Q alpha x ha hx hR]
    exact he x hx
