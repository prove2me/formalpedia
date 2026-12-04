-- Prove2me | solution 1 for ex74_part_iv_tripleLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:39:08.521149+00:00
-- url     : https://prove2.me/submissions/37ad6bc2-90f7-4a9c-91a8-af9efe48af49

import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_c3.hex_08.Thm_stableWeakPositivityAndMarginalsUnderReflectionV1
import Theorems.hex_8f.hex_64.Thm_rogozinStableSignedRegularityAndNegativeScalingV1
import Theorems.hex_6a.hex_39.Thm_rogozinConstantPositivityPrecludesCompoundPoissonV1
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Theorems.hex_e8.hex_63.Thm_completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_76.hex_10.Thm_actualStableNormalizedDualHeightPowersV1
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
import Theorems.hex_94.hex_42.Thm_positiveLevyJumpsForcePositiveLadderJumpTailV1
import Theorems.hex_ec.hex_05.Thm_nonzeroJumpKilledLaplacePowerIsSublinearV1
import Theorems.hex_bf.hex_0d.Thm_sublinearActualLadderPowerExcludesUpwardCreepingV1
import Theorems.hex_13.hex_8a.Thm_zeroCreepingProbabilityGivesStrictFiniteOvershootAEV1
import Theorems.hex_ae.hex_7b.Thm_actualBivariateStableLadderPotentialWithHeightDensityV1
import Theorems.hex_00.hex_cd.Thm_actualBivariateLadderLawRealAndCharacteristicSpecializationsV1
import Theorems.hex_0b.hex_38.Thm_stableProcessPositiveJumpIntensityDensityV1
import Theorems.hex_c2.hex_78.Thm_stablePowerTripleRectangleFromActualQuintupleLawV1
import Theorems.hex_d6.hex_6c.Thm_normalizedStableTripleLawFromPowerShapeV1
import Theorems.hex_d7.hex_0f.Thm_Kyprianou_Ch06_WorkerA_uniformSignedMarginalsForceBothRegular
import Theorems.hex_d9.hex_a6.Thm_rogozinStablePositiveLevelPassageFiniteV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch05 Kyprianou.Ch06 Kyprianou.Ch07
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (Pi U : Measure Real)
    (b : Real) (sigma2 : NNReal)
    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hRho : 0 < rho ∧ rho < 1)
    (hNoSubordinator : (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => X t omega)) ∧
      (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => -X t omega)))
    (hPositiveJumps : 0 < Pi (Set.Ioi 0))
    (hStableScaling : ∀ t : NNReal, 0 < t ->
       ∀ B : Set Real, MeasurableSet B ->
         P {omega | X t omega ∈ B} =
           P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t ->
       P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hAscendingPotential : ∀ B : Set Real, MeasurableSet B ->
       U B = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega ∈ B}
         ∂volume) :
    (∃ c : Real,
       0 < c ∧
       c = (Real.sin (Real.pi * alpha * rho) / Real.pi) *
         (Real.Gamma (alpha + 1) /
           (Real.Gamma (alpha * rho) *
            Real.Gamma (alpha * (1 - rho)))) ∧
       ∀ x : Real, 0 < x ->
       ∀ (Au Av Ay : Set Real),
         MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay ->
       P {omega | let lifetime : Omega → WithTop NNReal := fun _ => ⊤
         let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x omega
         Kyprianou.Ch05.PassageFinite X lifetime x omega ∧
         (X tau omega - x) ∈ Au ∧
         (x - Xleft tau omega) ∈ Av ∧
         (x - maximumBeforeUpcrossing X x omega) ∈ Ay} =
       ENNReal.ofReal c *
         ∫⁻ y : Real in (Ay ∩ Set.Icc 0 x),
           (∫⁻ v : Real in (Av ∩ Set.Ici y),
             (∫⁻ u : Real in (Au ∩ Set.Ioi 0),
               ENNReal.ofReal
                 ((x - y) ^ (alpha * rho - 1) *
                  (v - y) ^ (alpha * (1 - rho) - 1) /
                  ((v + u) ^ (1 + alpha))) ∂volume)
            ∂volume) ∂volume) := by
  classical
  let Q := P.completion
  let Xc (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let Yc (t : NNReal) (w : NullMeasurableSpace Omega P) := Xleft t w
  letI : IsProbabilityMeasure Q := ⟨(P.completion_apply univ).trans measure_univ⟩
  letI : Q.IsComplete := Measure.completion.isComplete P
  obtain ⟨hXc,hTripc,hYc⟩ :=
    realLevyTripletAndLeftVersionPreservedByCompletionV1 P X Xleft b sigma2 Pi hX hTriplet hLeft
  have hStablec (t : NNReal) (ht : 0 < t) (A : Set ℝ) (hA : MeasurableSet A) :
      Q {w | Xc t w ∈ A} = Q {w | ((t:ℝ)^(1/alpha))*Xc 1 w ∈ A} :=
    (P.completion_apply _).trans ((hStableScaling t ht A hA).trans (P.completion_apply _).symm)
  have hPosc (t : NNReal) (ht : 0 < t) : Q {w | 0 ≤ Xc t w} = ENNReal.ofReal rho :=
    (P.completion_apply _).trans (hPositivity t ht)
  obtain ⟨hSign,_,_⟩ := stableWeakPositivityAndMarginalsUnderReflectionV1 Q Xc alpha rho hXc
    hRho hStablec hPosc
  have hStrict (t : NNReal) (ht : 0 < t) : ENNReal.ofReal rho ≤ Q {w | 0 < Xc t w} := (hSign t ht).ge
  have hρpos := ENNReal.ofReal_pos.mpr hRho.1
  obtain ⟨hRu,hRd,_,_,_⟩ := rogozinStableSignedRegularityAndNegativeScalingV1 Q Xc alpha rho
    hXc hRho hStablec hPosc (ENNReal.ofReal rho) hρpos hStrict
  obtain ⟨G,Lu,Ld,hNat,hLu,hLd⟩ :=
    simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1 Q Xc hXc hRu hRd
  have hNC := rogozinConstantPositivityPrecludesCompoundPoissonV1 Q Xc rho hRho hPosc
  let ψ (θ : ℝ) : ℂ := -(Complex.I * ((b*θ:ℝ):ℂ) - (((sigma2:ℝ)*θ^2/2:ℝ):ℂ) +
    ∫ z, (Complex.exp (Complex.I*((θ*z:ℝ):ℂ)) - 1 -
      (if |z| < 1 then Complex.I*((θ*z:ℝ):ℂ) else 0)) ∂Pi)
  have hψ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I*((θ*Xc t w:ℝ):ℂ)) ∂Q) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ) := by
    simpa only [ψ,neg_mul_neg] using hTripc.2.2.2 t θ
  obtain ⟨Ld',ku,kd,Cu,Cd,hLd',⟨hKU,hCu,hPowU⟩,⟨hKD,hCd,hPowD⟩,hWH⟩ :=
    actualStableNormalizedDualHeightPowersV1 Q (fun t => G t) Xc Lu Ld hXc hNC hLu hLd
      hRd ψ hψ alpha rho hAlpha.1 hRho hStablec hPosc (ENNReal.ofReal rho) hρpos hStrict
  have hF := completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1 Q Xc hXc G hNat
  obtain ⟨η,drift,H,W,φ,hΦ,hKφ,_,hW,hV⟩ :=
    actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1 Q (fun t => G t)
      Xc Lu Ld' b sigma2 Pi hXc hNC hTripc hLu hLd' hF.1 hF.2
      (completedNaturalFiltrationFutureRectanglesV1 Q G Xc hXc hNat)
      ψ ku kd hψ hKU hKD (by simpa only [neg_mul] using hWH)
  have hJump := positiveLevyJumpsForcePositiveLadderJumpTailV1 Pi H W hPositiveJumps hW hV
  have hφPow (s : ℝ) (hs : 0 < s) : φ s = Cu*s^(alpha*rho) := by
    simpa only [hKφ s hs.le,Complex.ofReal_re] using hPowU s hs
  have hp := nonzeroJumpKilledLaplacePowerIsSublinearV1 η drift Cu (alpha*rho) H φ
    hΦ hCu hJump hφPow
  have hCreep := sublinearActualLadderPowerExcludesUpwardCreepingV1 Q Xc (fun t => G t)
    Lu ku hXc hNC hLu (by
      intro a z ha hz t
      simpa only [neg_add,neg_mul,sub_eq_add_neg] using hKU a z ha hz t) Cu (alpha*rho) hp hPowU
  have hOver (x : ℝ) (hx : 0 < x) :=
    zeroCreepingProbabilityGivesStrictFiniteOvershootAEV1 Q Xc x hXc (hCreep x hx)
  let N := fun t w => -Xc t w
  have hN := Kyprianou.Ch07.realLevyProcessNegation Q Xc hXc
  have ha : 0 < alpha*rho := mul_pos hAlpha.1 hRho.1
  have hd : 0 < alpha*(1-rho) := mul_pos hAlpha.1 (sub_pos.mpr hRho.2)
  obtain ⟨U1,hU1,A,hA,hAeq⟩ := actualBivariateStableLadderPotentialWithHeightDensityV1 Q Xc
    (fun t => G t) Lu hXc hLu ku hKU Cu (alpha*rho) hCu ha hPowU
  obtain ⟨U2,hU2,D,hD,hDeq⟩ := actualBivariateStableLadderPotentialWithHeightDensityV1 Q N
    (fun t => G t) Ld' hN hLd' kd hKD Cd (alpha*(1-rho)) hCd hd hPowD
  obtain ⟨J,hJ,hJeq⟩ := stableProcessPositiveJumpIntensityDensityV1 Q Xc b sigma2 Pi hXc hTripc
    alpha hAlpha.1 hPositiveJumps hStablec
  let wgt (z : ℝ) := ENNReal.ofReal (min 1 (z^2))
  have hwgt : Measurable wgt := by dsimp [wgt]; fun_prop
  have hWgtNZ : ∀ᵐ z ∂Pi, wgt z ≠ 0 := by
    have hz : ∀ᵐ z ∂Pi, z ≠ (0:ℝ) := by
      rw [ae_iff]
      rw [show {z : ℝ | ¬ z ≠ 0} = {0} from by ext z; simp]
      exact hTripc.1
    filter_upwards [hz] with z hn
    exact (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (sq_pos_of_ne_zero hn))).ne'
  letI : IsFiniteMeasure (Pi.withDensity wgt) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hTripc.2.1⟩
  letI : SFinite Pi := sFinite_of_absolutelyContinuous
    (ν := Pi.withDensity wgt) (withDensity_absolutelyContinuous' hwgt.aemeasurable hWgtNZ)
  have hChU := (actualBivariateLadderLawRealAndCharacteristicSpecializationsV1 Q Xc Lu ku hKU).2
  have hCd0 := (actualBivariateLadderLawRealAndCharacteristicSpecializationsV1 Q N Ld' kd hKD).2
  have hShape := stablePowerTripleRectangleFromActualQuintupleLawV1 Q Xc Yc (fun t => G t)
    Lu Ld' b sigma2 Pi U1 U2 ψ (ku 0) (kd 0) hXc hNC hTripc hYc hLu hLd' hU1 hU2 hψ
    hChU (by
      intro r θ
      simpa only [N,Complex.ofReal_neg,mul_neg,neg_neg] using hCd0 r (-θ)) hWH
    (alpha*rho) (alpha*(1-rho)) alpha A D J hA hD hJ hAeq hDeq hJeq hOver
  let death : NullMeasurableSpace Omega P → WithTop NNReal := fun _ => ⊤
  let B (x : ℝ) (Au Av Ay : Set ℝ) := {w | let t := passageFiniteTime Xc death x w
    PassageFinite Xc death x w ∧ Xc t w-x ∈ Au ∧ x-Yc t w ∈ Av ∧
      x-maximumBeforeUpcrossing Xc x w ∈ Ay}
  have h1 : Q (B 1 univ univ univ) = 1 := by
    have hS (t : NNReal) (ht : 0 < t) : Q {w | Xc t w < 0} = ENNReal.ofReal (1-rho) := by
      rw [show {w | Xc t w < 0} = {w | 0 ≤ Xc t w}ᶜ from by ext w; simp [not_le],
        measure_compl (measurableSet_le measurable_const (hXc.1 t)) (measure_ne_top _ _),
        measure_univ,hPosc t ht]
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ hRho.1.le]
    have hR := (Kyprianou.Ch06.WorkerA.uniformSignedMarginalsForceBothRegular Q Xc hXc
      (min rho (1-rho)) (lt_min hRho.1 (sub_pos.mpr hRho.2)) (by
        intro t ht
        simp only [measureReal_def,hS t ht,hSign t ht,ENNReal.toReal_ofReal hRho.1.le,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hRho.2.le)]
        exact ⟨min_le_left _ _,min_le_right _ _⟩)).1
    have hFin := rogozinStablePositiveLevelPassageFiniteV1 Q Xc alpha hAlpha.1 hXc hStablec hR 1 one_pos
    have hE (w : NullMeasurableSpace Omega P) :
        firstEntranceTime Xc 0 (Ioi (1:ℝ)) w = strictUpcrossing Xc death 1 w := by
      unfold firstEntranceTime strictUpcrossing
      simp only [death,zero_add,mem_Ioi,WithTop.coe_lt_top,true_and]
    simpa only [B,mem_univ,and_true,PassageFinite,hE] using hFin
  have hsum : alpha*rho + alpha*(1-rho) = alpha := by ring
  have hCoeff := (normalizedStableTripleLawFromPowerShapeV1 Q B
    (alpha*rho) (alpha*(1-rho)) (A*D*J) ha hp hd (mul_pos (mul_pos hA hD) hJ) h1 (by
      intro x hx Au Av Ay hu hv hy
      simpa only [B,death,hsum] using hShape x hx Au Av Ay hu hv hy)).1
  refine ⟨A*D*J,mul_pos (mul_pos hA hD) hJ,?_,?_⟩
  · simpa only [hsum,← mul_assoc] using hCoeff
  · intro x hx Au Av Ay hu hv hy
    exact (P.completion_apply _).symm.trans (hShape x hx Au Av Ay hu hv hy)
