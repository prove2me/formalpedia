-- Prove2me | solution 1 for vigonOriginalPositiveOvershootHasAscendingJumpRenewalKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:25:07.756356+00:00
-- url     : https://prove2.me/submissions/4dd53a6d-635c-4b65-9a17-052396b6ade7

import Mathlib
import Theorems.hex_0f.hex_25.Thm_independentExponentialProductClockDiscountedOccupationV1
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_09.hex_ca.Thm_Kyprianou_Ch06_expClockSupremumActualLadderRatio
import Theorems.hex_0c.hex_ca.Thm_admissibleLocalTimePullsBackAlongIndependentProductV1
import Theorems.hex_24.hex_73.Thm_realLevyProcessPullsBackAlongIndependentProductV1
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
import Theorems.hex_e5.hex_16.Thm_Kyprianou_Ch06_strictPassageClockIdentityComplete
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_5b.hex_b3.Thm_Kyprianou_Ch05_nonzeroUnkilledLaplaceExponentPositiveV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Theorems.hex_a5.hex_38.Thm_killedSubordinatorPositiveOvershootTailRenewalKernelV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_05.hex_3c.Thm_syntheticKilledHeightPotentialFamilyForTripletV1
import Theorems.hex_7c.hex_80.Thm_finiteHeightMeasureUniqueOfPositiveLaplaceV1
import Theorems.hex_46.hex_c6.Thm_Kyprianou_Ch05_WorkerF_killedOvershootAE
import Theorems.hex_09.hex_6c.Thm_Kyprianou_Ch05_killedPassageBoundaryAEV1
import Theorems.hex_0f.hex_b4.Thm_killedHeightOvershootUnconditionalTransformAtPositiveExponentV1
import Theorems.hex_b1.hex_75.Thm_actualScalarRenewalPotentialLaplaceFromTimeTestsV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem commonIndependentScaledExponentialClockV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] :
    ∃ (mu : Measure NNReal) (hmu : IsProbabilityMeasure mu),
      let Q := P.prod mu
      let e (a : ℝ) (z : Omega × NNReal) := z.2 / a.toNNReal
      (∀ᵐ z ∂Q, 0 < z.2) ∧
      (∀ a : ℝ, Measurable (e a)) ∧
      (∀ a : ℝ, 0 < a → ∀ t : NNReal,
        Q {z | t < e a z} = ENNReal.ofReal (Real.exp (-a*(t:ℝ)))) ∧
      (∀ (a : ℝ) (A : Set Omega) (B : Set NNReal),
        MeasurableSet A → MeasurableSet B →
        Q {z | z.1 ∈ A ∧ e a z ∈ B} = P A * Q {z | e a z ∈ B}) := by
  letI : MeasurableSpace Unit := ⊤
  let P₀ := Measure.dirac ()
  letI : IsProbabilityMeasure P₀ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  obtain ⟨Q₀,hQ₀,_,he,_,_⟩ := independentExponentialProductClockDiscountedOccupationV1
    P₀ 1 zero_lt_one
  letI : IsProbabilityMeasure Q₀ := hQ₀
  let mu := Measure.map Prod.snd Q₀
  letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  let Q := P.prod mu
  have he₀ (t : NNReal) : mu (Ioi t) = ENNReal.ofReal (Real.exp (-(t:ℝ))) := by
    rw [show mu = Measure.map Prod.snd Q₀ from rfl,Measure.map_apply measurable_snd measurableSet_Ioi]
    change Q₀ {z : Unit × NNReal | t < z.2} = _
    simpa only [neg_mul,one_mul] using he t
  refine ⟨mu,inferInstance,?_,?_,?_,?_⟩
  · apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const measurable_snd)).2
    have hEq : {z : Omega × NNReal | 0 < z.2} = (univ : Set Omega) ×ˢ Ioi 0 := by ext z; simp
    change Q {z : Omega × NNReal | 0 < z.2} = 1
    rw [hEq,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,one_mul,he₀]
    simp
  · intro a
    exact measurable_snd.div_const a.toNNReal
  · intro a ha t
    have ha0 : 0 < a.toNNReal := Real.toNNReal_pos.mpr ha
    have hEq : {z : Omega × NNReal | t < z.2 / a.toNNReal} =
        (univ : Set Omega) ×ˢ Ioi (t*a.toNNReal) := by
      ext z
      simp [lt_div_iff₀ ha0]
    change Q {z : Omega × NNReal | t < z.2 / a.toNNReal} = _
    rw [hEq,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,one_mul,he₀]
    push_cast
    rw [Real.coe_toNNReal a ha.le]
    congr 2
    ring
  · intro a A B hA hB
    let D : Set NNReal := {u | u/a.toNNReal ∈ B}
    have hEq : {z : Omega × NNReal | z.1 ∈ A ∧ z.2/a.toNNReal ∈ B} = A ×ˢ D := rfl
    have hEq' : {z : Omega × NNReal | z.2/a.toNNReal ∈ B} = (univ : Set Omega) ×ˢ D := by
      ext z; simp [D]
    change Q {z : Omega × NNReal | z.1 ∈ A ∧ z.2/a.toNNReal ∈ B} =
      P A * Q {z : Omega × NNReal | z.2/a.toNNReal ∈ B}
    rw [hEq,hEq',show Q = P.prod mu from rfl,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]


private theorem oneSidedLadderRatioIdentifiesDiscountedMaximumLawV1
    (mu : Measure ℝ) [IsFiniteMeasure mu] (U : Measure (ℝ × ℝ))
    (hPos : ∀ᵐ y ∂mu, 0 ≤ y) (a : ℝ) (k : ℝ → ℝ)
    (hK0 : 0 < k 0)
    (hU : ∀ b : ℝ, 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
        (ENNReal.ofReal (k b))⁻¹)
    (hRatio : ∀ b : ℝ, 0 ≤ b →
      k b * (∫ y, Real.exp (-b*y) ∂mu) = k 0) :
    mu = ENNReal.ofReal (k 0) •
      (Measure.map Prod.snd (U.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1))))) := by
  classical
  let f (b y : ℝ) := Real.exp (-b*y)
  let d (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*z.1))
  have hd : Measurable d := by dsimp only [d]; fun_prop
  have hf (b : ℝ) : Measurable (f b) := by dsimp only [f]; fun_prop
  have hF (b : ℝ) (hb : 0 ≤ b) : Integrable (f b) mu := by
    apply (integrable_const (1:ℝ)).mono' (hf b).aestronglyMeasurable
    filter_upwards [hPos] with y hy
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hy)
  have hNonneg (b : ℝ) : 0 ≤ ∫ y, f b y ∂mu :=
    integral_nonneg (fun y => Real.exp_nonneg _)
  have hK (b : ℝ) (hb : 0 ≤ b) : 0 < k b := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (hNonneg b)
    have hr := hRatio b hb
    change k b*(∫ y, f b y ∂mu)=k 0 at hr
    exact (not_le_of_gt hK0) (hr ▸ hh)
  let nu : Measure ℝ := ENNReal.ofReal (k 0) • Measure.map Prod.snd (U.withDensity d)
  have hL (b : ℝ) (hb : 0 ≤ b) : (∫⁻ y, ENNReal.ofReal (f b y) ∂mu) =
      ENNReal.ofReal (k 0) * (ENNReal.ofReal (k b))⁻¹ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF b hb) (Eventually.of_forall (fun _ => Real.exp_nonneg _))]
    have he : (∫ y, f b y ∂mu) = k 0 / k b := by
      apply (eq_div_iff (ne_of_gt (hK b hb))).mpr
      rw [mul_comm]
      exact hRatio b hb
    rw [he,ENNReal.ofReal_div_of_pos (hK b hb),div_eq_mul_inv]
  have hR (b : ℝ) (hb : 0 ≤ b) : (∫⁻ y, ENNReal.ofReal (f b y) ∂nu) =
      ENNReal.ofReal (k 0) * (ENNReal.ofReal (k b))⁻¹ := by
    have hf' : Measurable (fun y => ENNReal.ofReal (f b y)) := (hf b).ennreal_ofReal
    unfold nu
    rw [lintegral_smul_measure,lintegral_map hf' measurable_snd]
    have hfc : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (f b z.2)) := hf'.comp measurable_snd
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hfc,smul_eq_mul,← hU b hb]
    congr 1
    apply lintegral_congr
    intro z
    simp only [d,f,Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  change mu = nu
  apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
  · intro b hb
    change (∫⁻ y, ENNReal.ofReal (f b y) ∂mu) < ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal (hF b hb.le) (Eventually.of_forall (fun _ => Real.exp_nonneg _))]
    exact ENNReal.ofReal_lt_top
  · intro b hb
    change (∫⁻ y, ENNReal.ofReal (f b y) ∂mu) = ∫⁻ y, ENNReal.ofReal (f b y) ∂nu
    rw [hL b hb.le,hR b hb.le]


private theorem scaledExponentialMaximumHasActualLadderRatioV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hNC : ∀ (mu : Measure NNReal) [IsProbabilityMeasure mu],
      ¬ IsSubordinatorProcess (P.prod mu) (fun t z => X t z.1))
    (k : ℝ → ℝ → ℝ)
    (hk : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
          b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*k a b))
    (U : Measure (ℝ × ℝ))
    (hUL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) = (ENNReal.ofReal (k a b))⁻¹) :
    ∃ (mu : Measure NNReal) (hmu : IsProbabilityMeasure mu),
      let Q := P.prod mu
      let E (a : ℝ) (z : Omega × NNReal) := z.2/a.toNNReal
      let M (a : ℝ) (z : Omega × NNReal) := runningMaximum X (E a z) z.1
      (∀ a : ℝ, Measurable (E a)) ∧
      (∀ (a : ℝ), 0 < a → ∀ t : NNReal,
        Q {z | t < E a z} = ENNReal.ofReal (Real.exp (-a*(t:ℝ)))) ∧
      (∀ (a : ℝ), 0 < a → ∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set ℝ) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        Q {z | E a z ∈ B ∧ ∀ i, X (times i) z.1 ∈ A i} =
          Q {z | E a z ∈ B} * Q {z | ∀ i, X (times i) z.1 ∈ A i}) ∧
      (∀ᵐ z ∂Q, 0 < z.2) ∧
      (∀ a : ℝ, AEMeasurable (M a) Q ∧ (∀ᵐ z ∂Q, 0 ≤ M a z)) ∧
      (∀ a : ℝ, 0 < a →
        0 < k a 0 ∧ Q.map (M a) = ENNReal.ofReal (k a 0) •
          (Measure.map Prod.snd (U.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1)))))) := by
  classical
  obtain ⟨mu,hmu,hPositive,he,heLaw,hInd⟩ := commonIndependentScaledExponentialClockV1 P
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let E (a : ℝ) (z : Omega × NNReal) := z.2/a.toNNReal
  let M (a : ℝ) (z : Omega × NNReal) := runningMaximum X (E a z) z.1
  let X' (t : NNReal) (z : Omega × NNReal) := X t z.1
  let L' (t : NNReal) (z : Omega × NNReal) := L t z.1
  let F' (t : NNReal) := (F t).comap (Prod.fst : Omega × NNReal → Omega)
  have hX' : IsRealLevyProcess Q X' := realLevyProcessPullsBackAlongIndependentProductV1 P mu X hX
  have hL' : IsAdmissibleLocalTimeAtMaximum Q F' X' L' :=
    admissibleLocalTimePullsBackAlongIndependentProductV1 P mu 0 F X L hL
  have hk' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : NNReal) :
      (∫ z, let t := inverseLocalTime L' r z
        if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
          b*runningMaximum X' (t.untopD 0) z) ∂Q) = Real.exp (-(r:ℝ)*k a b) := by
    let g (w : Omega) := let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
          b*runningMaximum X (t.untopD 0) w)
    change (∫ z, g z.1 ∂(P.prod mu)) = _
    rw [integral_fun_fst]
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,g] using hk a b ha hb r
  have hInd' (a : ℝ) (_ : 0 < a) (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal)
      (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) :
      Q {z | E a z ∈ B ∧ ∀ i, X' (times i) z ∈ A i} =
        Q {z | E a z ∈ B} * Q {z | ∀ i, X' (times i) z ∈ A i} := by
    let D : Set Omega := {w | ∀ i, X (times i) w ∈ A i}
    have hD : MeasurableSet D := by
      change MeasurableSet {w | ∀ i, X (times i) w ∈ A i}
      rw [show {w | ∀ i, X (times i) w ∈ A i} = ⋂ i, (X (times i)) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter (fun i => hX.1 _ (hA i))
    have hDprod : {z : Omega × NNReal | ∀ i, X' (times i) z ∈ A i} = D ×ˢ (univ : Set NNReal) := by
      ext z; simp [D,X']
    rw [hDprod,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,mul_one,mul_comm]
    have hh := hInd a D B hD hB
    have hs : {z : Omega × NNReal | z.1 ∈ D ∧ E a z ∈ B} =
        {z | E a z ∈ B ∧ ∀ i, X' (times i) z ∈ A i} := by
      ext z
      exact and_comm
    rw [hs] at hh
    exact hh
  have hM (a : ℝ) : AEMeasurable (M a) Q :=
    Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 Q X' hX' (E a) (he a).aemeasurable
  have hMpos (a : ℝ) : ∀ᵐ z ∂Q, 0 ≤ M a z := by
    filter_upwards [hX'.2.1,hX'.2.2.2.2] with w hz hw
    let t := E a w
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X' u w) (fun u => (hw u).1) (fun u => by
        rcases (hw u).2 with h | h
        · subst u; exact ⟨X' 0 w,by simp⟩
        · exact h) t
    have hBound : BddAbove ((fun u => X' u w) '' Icc 0 t) :=
      ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    change 0 ≤ runningMaximum X' t w
    rw [← hz]
    exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hR := Kyprianou.Ch06.expClockSupremumActualLadderRatio Q X' E hX'
    (fun a _ => he a) heLaw hInd' (hNC mu) L' F' k hL' hk'
  refine ⟨mu,hmu,he,heLaw,hInd',hPositive,fun a => ⟨hM a,hMpos a⟩,?_⟩
  intro a ha
  obtain ⟨hK,hRatio⟩ := hR a ha
  let nu := Q.map (M a)
  have hp : ∀ᵐ y ∂nu, 0 ≤ y := by
    rw [ae_iff]
    have hs : MeasurableSet {y : ℝ | ¬ 0 ≤ y} := (measurableSet_le measurable_const measurable_id).compl
    rw [show nu = Q.map (M a) from rfl,Measure.map_apply_of_aemeasurable (hM a) hs]
    exact ae_iff.mp (hMpos a)
  letI : IsFiniteMeasure nu := ⟨by
    rw [show nu = Q.map (M a) from rfl,Measure.map_apply_of_aemeasurable (hM a) MeasurableSet.univ]
    exact measure_lt_top Q _⟩
  refine ⟨hK,?_⟩
  apply oneSidedLadderRatioIdentifiesDiscountedMaximumLawV1 nu U hp a (k a) hK (fun b hb => hUL a b ha.le hb)
  intro b hb
  have hMeas : Measurable (fun y : ℝ => Real.exp (-b*y)) := by fun_prop
  rw [show nu = Q.map (M a) from rfl,integral_map (hM a) hMeas.aestronglyMeasurable]
  exact hRatio b hb

private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
    rw [ae_iff] at hh ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
  have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
    rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
  refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
  · intro s t
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
      Measure.map (X t ∘ pi) Q
    rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
    exact hS s t
  · intro n times htimes A hA
    let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
    have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
      rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter fun i => hD i (hA i)
    change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
      ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
    rw [hme _ hAll]
    simp_rw [hme _ (hD _ (hA _))]
    exact hI n times htimes A hA

private theorem bochnerIntegralPreservedByCompletionV1
    {Omega E : Type} [m : MeasurableSpace Omega]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (P : Measure Omega) (f : Omega → E) :
    (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
  classical
  let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : P.completion.trim hle = P := by
    apply @Measure.ext Omega m
    intro B hB
    exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
  by_cases h : AEStronglyMeasurable f P
  · have h' : AEStronglyMeasurable f (P.completion.trim hle) :=
      (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr h
    exact (integral_trim_ae hle h').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
  · have hc : ¬ AEStronglyMeasurable (fun w : NullMeasurableSpace Omega P => f w) P.completion := by
      intro he
      have hm : Measurable (fun w : NullMeasurableSpace Omega P => f w) := by
        exact he.stronglyMeasurable_mk.measurable.congr_ae he.ae_eq_mk.symm
      have hn : NullMeasurable f P := fun B hB => hm hB
      exact h hn.aemeasurable.aestronglyMeasurable
    rw [integral_undef (fun hw => hc hw.aestronglyMeasurable),
      integral_undef (fun hw => h hw.aestronglyMeasurable)]

private theorem realLevyProcessPreservedBySimultaneousAEPathVersionV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (X Y : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hm : ∀ t, Measurable (Y t))
    (hEq : ∀ᵐ w ∂P, ∀ t : NNReal, Y t w = X t w) :
    IsRealLevyProcess P Y := by
  obtain ⟨_,h0,hS,hI,hPath⟩ := hX
  refine ⟨hm,?_,?_,?_,?_⟩
  · filter_upwards [h0,hEq] with w hw he
    exact (he 0).trans hw
  · intro s t
    have hE : (fun w => Y (s+t) w-Y s w) =ᵐ[P] fun w => X (s+t) w-X s w := by
      filter_upwards [hEq] with w hw
      simp only [hw]
    rw [Measure.map_congr hE,Measure.map_congr (hEq.mono (fun _ hw => hw t)),hS s t]
  · intro n times htimes A hA
    let DX (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    let DY (i : Fin n) (w : Omega) := Y (times i.succ) w-Y (times i.castSucc) w
    have hDX (i : Fin n) : {w | DY i w ∈ A i} =ᵐ[P] {w | DX i w ∈ A i} := by
      filter_upwards [hEq] with w hw
      change (DY i w ∈ A i) = (DX i w ∈ A i)
      simp only [DX,DY,hw]
    have hAll : {w | ∀ i : Fin n, DY i w ∈ A i} =ᵐ[P] {w | ∀ i : Fin n, DX i w ∈ A i} := by
      filter_upwards [hEq] with w hw
      change (∀ i : Fin n, DY i w ∈ A i) = (∀ i : Fin n, DX i w ∈ A i)
      simp only [DX,DY,hw]
    change P {w | ∀ i : Fin n, DY i w ∈ A i} = ∏ i : Fin n, P {w | DY i w ∈ A i}
    rw [measure_congr hAll]
    simp_rw [measure_congr (hDX _)]
    exact hI n times htimes A hA
  · filter_upwards [hPath,hEq] with w hw he
    simpa only [funext he] using hw

private theorem realLevyProcessAllowsEverywhereZeroStartVersionV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ Y : NNReal → Omega → ℝ, IsRealLevyProcess P Y ∧
      (∀ w, Y 0 w = 0) ∧ (∀ᵐ w ∂P, ∀ t, Y t w = X t w) := by
  let Y (t : NNReal) (w : Omega) := if t = 0 then 0 else X t w
  have he : ∀ᵐ w ∂P, ∀ t, Y t w = X t w := by
    filter_upwards [hX.2.1] with w hw t
    by_cases ht : t = 0
    · subst t
      simp [Y,hw]
    · simp [Y,ht]
  refine ⟨Y,realLevyProcessPreservedBySimultaneousAEPathVersionV1 P X Y hX ?_ he,?_,he⟩
  · intro t
    by_cases ht : t = 0
    · simp [Y,ht,measurable_const]
    · simpa only [Y,ht,if_false] using hX.1 t
  · intro w
    simp [Y]

private theorem strictPassageClockIdentityOnAnySampleSpaceV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (p beta x : ℝ) (hp : 0 < p) (hb : 0 ≤ beta)
    (hLaw : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then 0 else Real.exp (-p * (((tau.untopD 0 : NNReal):ℝ)) -
        beta * X (tau.untopD 0) w) ∂P) =
      (∫ w, if x < runningMaximum X (e w) w
        then Real.exp (-beta * runningMaximum X (e w) w) else 0 ∂P) /
      (∫ w, Real.exp (-beta * runningMaximum X (e w) w) ∂P) := by
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := id
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let Xc (t : NNReal) (w : NullMeasurableSpace Omega P) := X t (pi w)
  let ec (w : NullMeasurableSpace Omega P) := e (pi w)
  have hXc : IsRealLevyProcess P.completion Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  obtain ⟨Y,hY,hzero,hAE⟩ :=
    realLevyProcessAllowsEverywhereZeroStartVersionV1 P.completion Xc hXc
  have hIC (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set NNReal)
      (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) :
      P.completion {w | ec w ∈ B ∧ ∀ i, Y (times i) w ∈ A i} =
        P.completion {w | ec w ∈ B} * P.completion {w | ∀ i, Y (times i) w ∈ A i} := by
    have h₁ : {w | ec w ∈ B ∧ ∀ i, Y (times i) w ∈ A i} =ᵐ[P.completion]
        {w | ec w ∈ B ∧ ∀ i, Xc (times i) w ∈ A i} := by
      filter_upwards [hAE] with w hw
      change (ec w ∈ B ∧ ∀ i, Y (times i) w ∈ A i) = (ec w ∈ B ∧ ∀ i, Xc (times i) w ∈ A i)
      simp only [hw]
    have h₂ : {w | ∀ i, Y (times i) w ∈ A i} =ᵐ[P.completion]
        {w | ∀ i, Xc (times i) w ∈ A i} := by
      filter_upwards [hAE] with w hw
      change (∀ i, Y (times i) w ∈ A i) = (∀ i, Xc (times i) w ∈ A i)
      simp only [hw]
    rw [measure_congr h₁,measure_congr h₂]
    exact hInd k times A B hA hB
  have hLawc (t : NNReal) : P.completion {w | t < ec w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))) := hLaw t
  have hComplete := strictPassageClockIdentityComplete P.completion Y hY hzero ec
    (he.comp hpi) p beta x hp hb hLawc hIC
  let pass (Z : NNReal → NullMeasurableSpace Omega P → ℝ)
      (w : NullMeasurableSpace Omega P) : ℝ :=
    let tau := firstEntranceTime Z 0 (Ioi x) w
    if tau = ⊤ then 0 else Real.exp (-p * (((tau.untopD 0 : NNReal):ℝ)) -
      beta * Z (tau.untopD 0) w)
  let g (Z : NNReal → NullMeasurableSpace Omega P → ℝ)
      (w : NullMeasurableSpace Omega P) : ℝ := Real.exp (-beta * runningMaximum Z (ec w) w)
  let f (Z : NNReal → NullMeasurableSpace Omega P → ℝ)
      (w : NullMeasurableSpace Omega P) : ℝ :=
    if x < runningMaximum Z (ec w) w then g Z w else 0
  have ht (w : NullMeasurableSpace Omega P) (hw : ∀ t, Y t w = Xc t w) :
      firstEntranceTime Y 0 (Ioi x) w = firstEntranceTime Xc 0 (Ioi x) w := by
    simp only [firstEntranceTime,hw]
  have hm (w : NullMeasurableSpace Omega P) (hw : ∀ t, Y t w = Xc t w) :
      runningMaximum Y (ec w) w = runningMaximum Xc (ec w) w := by
    simp only [runningMaximum,hw]
  have hp' : pass Y =ᵐ[P.completion] pass Xc := by
    filter_upwards [hAE] with w hw
    simp only [pass,ht w hw,hw]
  have hg' : g Y =ᵐ[P.completion] g Xc := by
    filter_upwards [hAE] with w hw
    simp only [g,hm w hw]
  have hf' : f Y =ᵐ[P.completion] f Xc := by
    filter_upwards [hAE] with w hw
    simp only [f,hm w hw,g]
  change (∫ w, pass Y w ∂P.completion) = (∫ w, f Y w ∂P.completion) /
    (∫ w, g Y w ∂P.completion) at hComplete
  rw [integral_congr_ae hp',integral_congr_ae hf',integral_congr_ae hg',
    bochnerIntegralPreservedByCompletionV1 P (pass Xc),
    bochnerIntegralPreservedByCompletionV1 P (f Xc),
    bochnerIntegralPreservedByCompletionV1 P (g Xc)] at hComplete
  exact hComplete

private theorem discountedMaximumMeasureWeightedTailRatioV1
    (mu : Measure ℝ) [IsFiniteMeasure mu] (U : Measure (ℝ × ℝ))
    (a b x c k : ℝ) (hb : 0 ≤ b) (hc : 0 < c) (hk : 0 < k)
    (hPos : ∀ᵐ y ∂mu, 0 ≤ y)
    (hMu : mu = ENNReal.ofReal c •
      (Measure.map Prod.snd (U.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1))))))
    (hkU : (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
      (ENNReal.ofReal k)⁻¹) :
    ((∫ y, if x < y then Real.exp (-b*y) else 0 ∂mu) /
      (∫ y, Real.exp (-b*y) ∂mu)) =
      k * (∫⁻ z in {z : ℝ × ℝ | x < z.2},
        ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U).toReal := by
  classical
  let f (y : ℝ) := Real.exp (-b*y)
  let g (y : ℝ) := if x < y then f y else 0
  let d (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*z.1))
  let j (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*z.1-b*z.2))
  let A : Set (ℝ × ℝ) := {z | x < z.2}
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_const measurable_id) hf measurable_const
  have hd : Measurable d := by dsimp only [d]; fun_prop
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_snd
  have hfN (y : ℝ) : 0 ≤ f y := Real.exp_nonneg _
  have hgN (y : ℝ) : 0 ≤ g y := by by_cases h : x < y <;> simp [g,h,hfN]
  have hfB : ∀ᵐ y ∂mu, ‖f y‖ ≤ 1 := by
    filter_upwards [hPos] with y hy
    rw [Real.norm_of_nonneg (hfN y)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hy)
  have hfi : Integrable f mu := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable hfB
  have hgi : Integrable g mu := by
    apply (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    filter_upwards [hfB] with y hy
    by_cases h : x < y
    · simpa only [g,if_pos h] using hy
    · simp [g,h]
  have push (u : ℝ → ℝ) (hu : Measurable u) :
      (∫⁻ y, ENNReal.ofReal (u y) ∂mu) =
      ENNReal.ofReal c * (∫⁻ z, d z * ENNReal.ofReal (u z.2) ∂U) := by
    rw [hMu, lintegral_smul_measure, lintegral_map hu.ennreal_ofReal measurable_snd]
    change ENNReal.ofReal c • (∫⁻ z, ENNReal.ofReal (u z.2) ∂U.withDensity d) = _
    have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (u z.2)) := hu.ennreal_ofReal.comp measurable_snd
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hm]
    rfl
  have hj (z : ℝ × ℝ) : d z * ENNReal.ofReal (f z.2) = j z := by
    simp only [d,f,j,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  have hjA (z : ℝ × ℝ) : d z * ENNReal.ofReal (g z.2) = A.indicator j z := by
    by_cases hz : z ∈ A
    · have hh : x < z.2 := hz
      rw [Set.indicator_of_mem hz,show g z.2 = f z.2 from if_pos hh,hj]
    · have hh : ¬ x < z.2 := hz
      rw [Set.indicator_of_notMem hz,show g z.2 = 0 from if_neg hh,ENNReal.ofReal_zero,mul_zero]
  have hRf : (∫ y, f y ∂mu) = c / k := by
    have h := push f hf
    simp_rw [hj] at h
    rw [hkU,← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hfN)] at h
    have h' := congrArg ENNReal.toReal h
    simpa [ENNReal.toReal_ofReal (integral_nonneg hfN),ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal hk.le,div_eq_mul_inv] using h'
  have hRg : (∫ y, g y ∂mu) = c * (∫⁻ z in A, j z ∂U).toReal := by
    have h := push g hg
    simp_rw [hjA] at h
    rw [lintegral_indicator hA,← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgN)] at h
    have h' := congrArg ENNReal.toReal h
    simpa [ENNReal.toReal_ofReal (integral_nonneg hgN),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le] using h'
  change (∫ y, g y ∂mu)/(∫ y, f y ∂mu) = k * (∫⁻ z in A, j z ∂U).toReal
  rw [hRg,hRf]
  field_simp [hc.ne',hk.ne']

private theorem oneSidedLadderPassageWeightedAtPositiveRateV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hNC : ∀ (mu : Measure NNReal) [IsProbabilityMeasure mu],
      ¬ IsSubordinatorProcess (P.prod mu) (fun t z => X t z.1))
    (k : ℝ → ℝ → ℝ) (V : Measure (ℝ × ℝ))
    (hk : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
          b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*k a b))
    (hV : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂V) = (ENNReal.ofReal (k a b))⁻¹)
    (a b x : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hkb : 0 < k a b) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then 0 else Real.exp (-a * (((tau.untopD 0 : NNReal):ℝ)) -
        b * X (tau.untopD 0) w) ∂P) =
      k a b * (∫⁻ z in {z : ℝ × ℝ | x < z.2},
        ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂V).toReal := by
  classical
  obtain ⟨mu,hmu,he,hlaw,hind,_,hm,hr⟩ :=
    scaledExponentialMaximumHasActualLadderRatioV1 P X F L hX hL hNC k hk V hV
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let E (z : Omega × NNReal) := z.2/a.toNNReal
  let M (z : Omega × NNReal) := runningMaximum X (E z) z.1
  let X' (t : NNReal) (z : Omega × NNReal) := X t z.1
  have hX' : IsRealLevyProcess Q X' :=
    realLevyProcessPullsBackAlongIndependentProductV1 P mu X hX
  let f (y : ℝ) := Real.exp (-b*y)
  let g (y : ℝ) := if x < y then f y else 0
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_const measurable_id) hf measurable_const
  let A := Q.map M
  have hMq : AEMeasurable M Q := (hm a).1
  have hApos : ∀ᵐ y ∂A, 0 ≤ y := by
    rw [ae_iff]
    have hs : MeasurableSet {y : ℝ | ¬ 0 ≤ y} := (measurableSet_le measurable_const measurable_id).compl
    rw [show A = Q.map M from rfl,Measure.map_apply_of_aemeasurable hMq hs]
    exact ae_iff.mp (hm a).2
  letI : IsFiniteMeasure A := ⟨by
    rw [show A = Q.map M from rfl,Measure.map_apply_of_aemeasurable hMq MeasurableSet.univ]
    exact measure_lt_top Q _⟩
  obtain ⟨hk0,hAM⟩ := hr a ha
  have hRatio := discountedMaximumMeasureWeightedTailRatioV1 A V a b x (k a 0) (k a b)
    hb hk0 hkb hApos hAM (hV a b ha.le hb)
  rw [show A = Q.map M from rfl,integral_map hMq hg.aestronglyMeasurable,
    integral_map hMq hf.aestronglyMeasurable] at hRatio
  have hC := strictPassageClockIdentityOnAnySampleSpaceV1 Q X' hX' E (he a) a b x ha hb
    (hlaw a ha) (hind a ha)
  let J (w : Omega) :=
    let t := firstEntranceTime X 0 (Ioi x) w
    if t = ⊤ then 0 else Real.exp (-a * (((t.untopD 0 : NNReal):ℝ)) -
      b * X (t.untopD 0) w)
  change (∫ z, J z.1 ∂Q) = (∫ z, g (M z) ∂Q) / (∫ z, f (M z) ∂Q) at hC
  rw [show Q = P.prod mu from rfl,integral_fun_fst] at hC
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hC
  exact hC.trans hRatio

private theorem strictUpperEntranceHeightMeasurableAndAtLeastLevelV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) (x : ℝ) :
    let T := firstEntranceTime X 0 (Ioi x)
    AEMeasurable T P ∧ AEMeasurable (fun w => X ((T w).untopD 0) w) P ∧
      (∀ᵐ w ∂P, T w ≠ ⊤ → x ≤ X ((T w).untopD 0) w) := by
  let T := firstEntranceTime X 0 (Ioi x)
  have htau : AEMeasurable T P := strictUpperEntranceAEMeasurable P X hX x
  have hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t :=
    hX.2.2.2.2.mono (fun _ hw t => (hw t).1)
  let t (w : Omega) : NNReal := (T w).untopD 0
  have hT : AEMeasurable t P := by
    refine ((htau.measurable_mk.untopD 0).aemeasurable).congr ?_
    filter_upwards [htau.ae_eq_mk] with w hw
    simp [t,hw]
  have hXt : AEMeasurable (fun w => X (t w) w) P := by
    refine (Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation
      P X hX.1 hr (hT.mk t) hT.measurable_mk).congr ?_
    filter_upwards [hT.ae_eq_mk] with w hw
    rw [hw]
  refine ⟨htau,hXt,?_⟩
  filter_upwards [hr] with w hw hfin
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hfin
  change (s : WithTop NNReal) = T w at hs
  have hts : t w = s := by
    change (T w).untopD 0 = s
    rw [← hs]
    rfl
  change x ≤ X (t w) w
  rw [hts]
  by_contra! hbad
  have he : ∀ᶠ u in nhdsWithin s (Ici s), X u w < x :=
    (hw s).tendsto (eventually_lt_nhds hbad)
  obtain ⟨δ,hδ,hε⟩ := Metric.mem_nhdsWithin_iff.mp he
  let e : NNReal := (δ/2).toNNReal
  have he' : (e:ℝ) = δ/2 := Real.coe_toNNReal _ (by positivity)
  have hse : s < s+e := by
    exact_mod_cast (show (s:ℝ) < ((s+e:NNReal):ℝ) by rw [NNReal.coe_add,he']; linarith)
  have hi : T w < ((s+e:NNReal):WithTop NNReal) := by
    rw [← hs]; exact WithTop.coe_lt_coe.mpr hse
  change firstEntranceTime X 0 (Ioi x) w < _ at hi
  unfold firstEntranceTime at hi
  obtain ⟨_,⟨u,hu,rfl⟩,hus⟩ := sInf_lt_iff.mp hi
  have hsu : s ≤ u := by
    apply WithTop.coe_le_coe.mp
    rw [hs]
    exact sInf_le ⟨u,hu,rfl⟩
  have hus' : u < s+e := WithTop.coe_lt_coe.mp hus
  have hd : dist u s < δ := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hsu))]
    have hu' : (u:ℝ) < (s:ℝ)+(e:ℝ) := by exact_mod_cast hus'
    rw [he'] at hu'
    linarith
  have hux : x < X u w := by simpa only [zero_add,mem_Ioi] using hu.2
  exact (not_lt_of_ge ((hε ⟨hd,hsu⟩).le)) hux

private theorem dominatedExponentialWeightsTendstoUndiscountedV1
    {Omega : Type} [MeasurableSpace Omega] (V : Measure Omega)
    (t : Omega → ℝ) (W : Omega → ℝ≥0∞)
    (ht : Measurable t) (hW : Measurable W)
    (ht0 : ∀ᵐ w ∂V, 0 ≤ t w)
    (hfin : (∫⁻ w, W w ∂V) ≠ ⊤)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => (∫⁻ w, ENNReal.ofReal (Real.exp (-(a n)*t w)) * W w ∂V).toReal)
      atTop (𝓝 (∫⁻ w, W w ∂V).toReal) := by
  apply (ENNReal.continuousAt_toReal hfin).tendsto.comp
  apply tendsto_lintegral_filter_of_dominated_convergence (bound := W)
  · exact Eventually.of_forall (fun n =>
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (ht.const_mul _))).mul hW)
  · exact Eventually.of_forall fun n => ht0.mono fun w hw => by
      have h : ENNReal.ofReal (Real.exp (-(a n)*t w)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha n)) hw))
      calc
        _ ≤ 1 * W w := by gcongr
        _ = W w := one_mul _
  · exact hfin
  · apply Eventually.of_forall
    intro w
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (-r*t w))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
    have h1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(a n)*t w))) atTop (𝓝 1) := by
      simpa only [Function.comp_def,neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one] using
        (hc.continuousAt (x := 0)).tendsto.comp ha0
    simpa only [one_mul] using ENNReal.Tendsto.mul h1 (Or.inl one_ne_zero)
      (tendsto_const_nhds (x := W w)) (Or.inr ENNReal.one_ne_top)


private theorem passageWeightedHeightTendstoUndiscountedV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (b x : ℝ) (hb : 0 ≤ b)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, let t := firstEntranceTime X 0 (Ioi x) w
      if t = ⊤ then 0 else Real.exp (-a n * (((t.untopD 0 : NNReal):ℝ)) -
        b * X (t.untopD 0) w) ∂P) atTop
      (𝓝 (∫ w, let t := firstEntranceTime X 0 (Ioi x) w
        if t = ⊤ then 0 else Real.exp (-b * X (t.untopD 0) w) ∂P)) := by
  classical
  let S := firstEntranceTime X 0 (Ioi x)
  obtain ⟨hS,hH,hHx⟩ := strictUpperEntranceHeightMeasurableAndAtLeastLevelV1 P X hX x
  let H (w : Omega) := X ((S w).untopD 0) w
  let Sm := hS.mk S
  let Hm := hH.mk H
  let T (w : Omega) : ℝ := ((Sm w).untopD 0 : NNReal)
  let W (w : Omega) : ℝ≥0∞ := if Sm w = ⊤ then 0 else ENNReal.ofReal (Real.exp (-b * Hm w))
  have hTm : Measurable T := NNReal.continuous_coe.measurable.comp (hS.measurable_mk.untopD 0)
  have hWm : Measurable W := Measurable.ite (measurableSet_eq_fun hS.measurable_mk measurable_const)
    measurable_const ((Real.continuous_exp.measurable.comp (hH.measurable_mk.const_mul _)).ennreal_ofReal)
  have hWb : ∀ᵐ w ∂P, W w ≤ ENNReal.ofReal (Real.exp (-b*x)) := by
    filter_upwards [hS.ae_eq_mk,hH.ae_eq_mk,hHx] with w hs hh hx
    change S w = Sm w at hs
    change H w = Hm w at hh
    change S w ≠ ⊤ → x ≤ H w at hx
    by_cases ht : Sm w = ⊤
    · simp [W,ht]
    · have hp : x ≤ Hm w := by rw [← hh]; exact hx (by rwa [hs])
      simp only [W,ht,if_false]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr hb)))
  have hf : (∫⁻ w, W w ∂P) ≠ ⊤ := by
    have hle : (∫⁻ w, W w ∂P) ≤ ENNReal.ofReal (Real.exp (-b*x)) := by
      calc
        _ ≤ ∫⁻ _ : Omega, ENNReal.ofReal (Real.exp (-b*x)) ∂P := lintegral_mono_ae hWb
        _ = _ := by simp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hlim := dominatedExponentialWeightsTendstoUndiscountedV1 P T W hTm hWm
    (Eventually.of_forall (fun _ => NNReal.coe_nonneg _)) hf a ha halim
  let G (r : ℝ) (w : Omega) :=
    if Sm w = ⊤ then (0:ℝ) else Real.exp (-r*T w-b*Hm w)
  have hG (r : ℝ) : Measurable (G r) := Measurable.ite
    (measurableSet_eq_fun hS.measurable_mk measurable_const) measurable_const
    (Real.continuous_exp.measurable.comp ((hTm.const_mul _).sub (hH.measurable_mk.const_mul _)))
  have hN (r : ℝ) (w : Omega) : 0 ≤ G r w := by
    by_cases hn : Sm w = ⊤ <;> simp [G,hn,Real.exp_nonneg]
  have hRep (r : ℝ) :
      (∫ w, let t := S w
        if t = ⊤ then 0 else Real.exp (-r * (((t.untopD 0 : NNReal):ℝ)) -
          b * X (t.untopD 0) w) ∂P) =
      (∫⁻ w, ENNReal.ofReal (Real.exp (-r*T w)) * W w ∂P).toReal := by
    calc
      _ = ∫ w, G r w ∂P := by
        apply integral_congr_ae
        filter_upwards [hS.ae_eq_mk,hH.ae_eq_mk] with w hs hh
        change S w = Sm w at hs
        change H w = Hm w at hh
        change (if S w = ⊤ then 0 else Real.exp (-r * (((S w).untopD 0 : NNReal):ℝ) -
          b*H w)) = G r w
        simp only [G,T,hs,hh]
      _ = _ := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hN r)) (hG r).aestronglyMeasurable]
        congr 1
        apply lintegral_congr
        intro w
        by_cases ht : Sm w = ⊤
        · simp [G,W,ht]
        · simp only [G,W,ht,if_false,sub_eq_add_neg,neg_mul]
          rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hz :
      (∫ w, let t := S w
        if t = ⊤ then 0 else Real.exp (-b * X (t.untopD 0) w) ∂P) =
        (∫⁻ w, W w ∂P).toReal := by
    simpa only [neg_zero,zero_mul,zero_sub,neg_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul] using hRep 0
  change Tendsto (fun n => ∫ w, let t := S w
      if t = ⊤ then 0 else Real.exp (-a n * (((t.untopD 0 : NNReal):ℝ)) -
        b * X (t.untopD 0) w) ∂P) atTop
      (𝓝 (∫ w, let t := S w
        if t = ⊤ then 0 else Real.exp (-b * X (t.untopD 0) w) ∂P))
  simpa only [hRep,hz] using hlim

private theorem oneSidedLadderPassageWeightedUndiscountedV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hNC : ∀ (mu : Measure NNReal) [IsProbabilityMeasure mu],
      ¬ IsSubordinatorProcess (P.prod mu) (fun t z => X t z.1))
    (k : ℝ → ℝ → ℝ) (V : Measure (ℝ × ℝ)) (hTime : ∀ᵐ z ∂V, 0 ≤ z.1)
    (hk : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
          b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*k a b))
    (hV : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂V) = (ENNReal.ofReal (k a b))⁻¹)
    (b x : ℝ) (hb : 0 ≤ b) (hkb : 0 < k 0 b)
    (hCont : ContinuousWithinAt (fun a => k a b) (Ici 0) 0) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then 0 else Real.exp (-b * X (tau.untopD 0) w) ∂P) =
      k 0 b * (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b*y)) ∂(V.map Prod.snd)).toReal := by
  classical
  let a (n : ℕ) : ℝ := (1/2:ℝ)^n
  have ha (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have hlim : Tendsto a atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hWithin : Tendsto a atTop (nhdsWithin 0 (Ici (0:ℝ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall (fun n => (ha n).le)⟩
  have hkLim : Tendsto (fun n => k (a n) b) atTop (𝓝 (k 0 b)) := hCont.tendsto.comp hWithin
  have hkPos : ∀ᶠ n in atTop, 0 < k (a n) b := hkLim (eventually_gt_nhds hkb)
  let A : Set (ℝ × ℝ) := {z | x < z.2}
  let W (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-b*z.2))
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_snd
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_snd.const_mul _))
  have hMass : (∫⁻ z, W z ∂V) = (ENNReal.ofReal (k 0 b))⁻¹ := by
    simpa only [W,neg_zero,zero_mul,zero_sub,neg_mul] using hV 0 b le_rfl hb
  have hWfinite : (∫⁻ z in A, W z ∂V) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := (∫⁻ z, W z ∂V))
    · rw [hMass]
      exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hkb))
    · exact setLIntegral_le_lintegral _ _
  have hR0 := dominatedExponentialWeightsTendstoUndiscountedV1 (V.restrict A) Prod.fst W
    measurable_fst hW (hTime.filter_mono (ae_mono Measure.restrict_le_self))
    hWfinite a (fun n => (ha n).le) hlim
  have hf (n : ℕ) (z : ℝ × ℝ) :
      ENNReal.ofReal (Real.exp (-a n*z.1)) * W z =
      ENNReal.ofReal (Real.exp (-a n*z.1-b*z.2)) := by
    simp only [W,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,sub_eq_add_neg,neg_mul]
  have hR : Tendsto (fun n => k (a n) b * (∫⁻ z in A,
      ENNReal.ofReal (Real.exp (-a n*z.1-b*z.2)) ∂V).toReal)
      atTop (𝓝 (k 0 b * (∫⁻ z in A, W z ∂V).toReal)) := by
    simpa only [hf] using hkLim.mul hR0
  have hL0 := passageWeightedHeightTendstoUndiscountedV1 P X hX b x hb a (fun n => (ha n).le) hlim
  have he := (hL0.congr' (hkPos.mono fun n hn =>
    oneSidedLadderPassageWeightedAtPositiveRateV1 P X F L hX hL hNC k V hk hV
      (a n) b x (ha n) hb hn))
  have hEq := tendsto_nhds_unique he hR
  have hMap :
      (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-b*y)) ∂(V.map Prod.snd)) =
      ∫⁻ z in A, W z ∂V := by
    have hY : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-b*y))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_id.const_mul _))
    rw [← lintegral_indicator measurableSet_Ioi,
      lintegral_map (hY.indicator measurableSet_Ioi) measurable_snd,← lintegral_indicator hA]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z.2 ∈ Ioi x from hz)]
    · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (show z.2 ∉ Ioi x from hz)]
  rwa [hMap]

private theorem actualLadderRealExponentAndPotentialV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ (k : ℝ → ℝ → ℝ) (U : Measure (NNReal × ℝ)),
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ k a b) ∧
      (∀ b : ℝ, 0 ≤ b → ContinuousWithinAt (fun a => k a b) (Ici 0) 0) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
            b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*k a b)) ∧
      (∀ B : Set (NNReal × ℝ), MeasurableSet B →
        U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
          t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        (∫⁻ z, ENNReal.ofReal (Real.exp (-a*(z.1:ℝ)-b*z.2)) ∂U) = (ENNReal.ofReal (k a b))⁻¹ := by
  classical
  obtain ⟨κ,hκ,hCont,_⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X L hX hLocal
  let k (a b : ℝ) := (κ (↑a : ℂ) (↑b : ℂ)).re
  have hLm (t : NNReal) : Measurable (L t) := (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl
  have hMono := hLocal.2.2.2.1.mono (fun _ hw => hw.2.1)
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hLm' (t : NNReal) : Measurable (L' t) := (hLm t).comp hpi
  have hMono' : ∀ᵐ w ∂P.completion, Monotone (fun r => L' r w) := hMono
  obtain ⟨U,hU⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1
    P.completion X' L' hX' hLm' hMono'
  have hUI (B : Set (NNReal × ℝ)) (hB : MeasurableSet B) :
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume := hU B hB
  have hReal := actualLadderPotentialRealLaplaceOnAnySpaceV1 P X L U hX hLm hMono hUI κ hκ
  refine ⟨k,U,fun a b ha hb => (hReal a b ha hb).2.1,?_,?_,hUI,?_⟩
  · intro b hb
    let f (a : ℝ) : ℂ × ℂ := ((↑a : ℂ),(↑b : ℂ))
    have hF : ContinuousWithinAt f (Ici 0) 0 :=
      (Complex.continuous_ofReal.prodMk continuous_const).continuousWithinAt
    have hMap : MapsTo f (Ici 0) {ab : ℂ × ℂ | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} := by
      intro a ha
      exact ⟨by simpa [f] using ha,by simpa [f] using hb⟩
    have h := hCont (f 0) (hMap (mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)))
    have h' := h.comp hF hMap
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt h'
  · intro a b ha hb r
    have hh := hκ (↑a : ℂ) (↑b : ℂ) (by simpa using ha) (by simpa using hb) r
    have hRe := (hReal a b ha hb).1
    let f (w : Omega) :=
      let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
        b*runningMaximum X (t.untopD 0) w)
    have he : (∫ w, (↑(f w) : ℂ) ∂P) =
      ∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-( (↑a:ℂ) * (↑((t.untopD 0 : NNReal):ℝ):ℂ) +
            (↑b:ℂ) * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P := by
      apply integral_congr_ae
      filter_upwards [] with w
      unfold f
      dsimp only
      split_ifs with h
      · simp
      · rw [Complex.ofReal_exp]
        push_cast
        congr 1
        ring
    rw [hh,integral_complex_ofReal,hRe] at he
    have he' : (↑(∫ w, f w ∂P) : ℂ) = ↑(Real.exp (-(r:ℝ)*k a b)) := by
      rw [Complex.ofReal_exp]
      push_cast
      exact he
    exact Complex.ofReal_injective he'
  · intro a b ha hb
    have he := (hReal a b ha hb).2.2
    let c : NNReal × ℝ → ℝ × ℝ := fun z => ((z.1:ℝ),z.2)
    have hc : Measurable c :=
      (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
    let f (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*z.1-b*z.2))
    have hf : Measurable f := by dsimp only [f]; fun_prop
    change (∫⁻ z, f z ∂(U.map c)) = _ at he
    rw [lintegral_map hf hc] at he
    exact he

private theorem actualLadderWeightedStrictUpperEntranceAtZeroRateV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (φ : ℝ → ℝ)
    (hTime : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, let u := inverseLocalTime L t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*φ b))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume)
    (b x : ℝ) (hb : 0 ≤ b) (hφ : 0 < φ b) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then 0 else Real.exp (-b * X (tau.untopD 0) w) ∂P) =
      φ b * ∫ y in Ioi x, Real.exp (-b*y) ∂U := by
  classical
  obtain ⟨k,U₂,_,hCont,hk,hV,hLap⟩ := actualLadderRealExponentAndPotentialV1 P X F L hX hL
  let c (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
  let V := U₂.map c
  have hc : Measurable c := (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hTest := hk 0 b le_rfl hb 1
  have hTest' := hTime 1 b hb
  simp only [neg_zero,zero_mul,zero_sub,neg_mul,NNReal.coe_one,one_mul] at hTest hTest'
  have hK : k 0 b = φ b := by
    have hh := Real.exp_injective (hTest.symm.trans hTest')
    linarith
  have hEq : U = V.map Prod.snd := by
    rw [show V = U₂.map c from rfl,Measure.map_map measurable_snd hc]
    change U = U₂.map Prod.snd
    ext B hB
    rw [Measure.map_apply measurable_snd hB,hU _ hB,hV _ (measurable_snd hB)]
    rfl
  have hPosTime : ∀ᵐ z ∂V, 0 ≤ z.1 := by
    rw [ae_iff]
    have hs : MeasurableSet {z : ℝ × ℝ | ¬ 0 ≤ z.1} :=
      (measurableSet_le measurable_const measurable_fst).compl
    rw [show V = U₂.map c from rfl,Measure.map_apply hc hs]
    rw [show c ⁻¹' {z : ℝ × ℝ | ¬ 0 ≤ z.1} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr (fun z hz => hz (NNReal.coe_nonneg _)),measure_empty]
  have hNC (mu : Measure NNReal) [IsProbabilityMeasure mu] :
      ¬ IsSubordinatorProcess (P.prod mu) (fun t (z : Omega × NNReal) => X t z.1) := by
    intro h
    apply hNonSub
    refine ⟨hX,?_⟩
    have hh := h.2
    rw [ae_iff] at hh ⊢
    have hs : {z : Omega × NNReal | ¬ Monotone (fun t => X t z.1)} =
        {w | ¬ Monotone (fun t => X t w)} ×ˢ (univ : Set NNReal) := by ext z; simp
    rw [hs,Measure.prod_prod,measure_univ,mul_one] at hh
    exact hh
  have hLapV (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) :
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-r*z.2)) ∂V) = (ENNReal.ofReal (k a r))⁻¹ := by
    have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-a*z.1-r*z.2))) := by fun_prop
    rw [show V = U₂.map c from rfl,lintegral_map hm hc]
    exact hLap a r ha hr
  have hResult := oneSidedLadderPassageWeightedUndiscountedV1 P X F L hX hL hNC
    k V hPosTime hk hLapV b x hb (hK.symm ▸ hφ) (hCont b hb)
  rw [hK,← hEq] at hResult
  have hm : Measurable (fun y : ℝ => Real.exp (-b*y)) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun y => Real.exp_nonneg (-b*y)))
    hm.aestronglyMeasurable]
  exact hResult
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem scaleUnkilledLaplaceTripletByPositiveRateV1
    (d c : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : IsKilledLaplaceTriplet 0 d ν φ) (hc : 0 < c) :
    IsKilledLaplaceTriplet 0 (c*d) (ENNReal.ofReal c • ν) (fun b => c*φ b) := by
  rcases hT with ⟨_,hd,hs,hI,hφ⟩
  refine ⟨le_rfl,mul_nonneg hc.le hd,?_,?_,?_⟩
  · rw [Measure.smul_apply,hs,smul_zero]
  · rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
  · intro b hb
    dsimp only
    rw [hφ b hb,Measure.restrict_smul,integral_smul_measure]
    simp only [ENNReal.toReal_ofReal hc.le,smul_eq_mul,zero_add]
    ring

private theorem unkilledSubordinatorHasInfiniteLifetimeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (hY : Kyprianou.Ch03.IsSubordinator P Y) :
    Kyprianou.Ch05.IsKilledSubordinator P Y (fun _ => (⊤ : WithTop NNReal)) 0 := by
  refine ⟨hY,le_rfl,measurable_const,fun _ _ => rfl,?_,?_⟩
  · intro t
    change P {w : Ω | (t : WithTop NNReal) < ⊤} = _
    rw [show {w : Ω | (t : WithTop NNReal) < ⊤} = univ from Set.eq_univ_of_forall (fun _ => WithTop.coe_lt_top _)]
    simp
  · rw [MeasurableSpace.comap_const]
    exact ProbabilityTheory.indep_bot_left _

private theorem pureOriginalKernelFromScaledHeightExponentV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsSubordinatorProcess P X)
    (Z : NNReal → Ω → ℝ) (hZ : Kyprianou.Ch03.IsSubordinator P Z)
    (hEq : ∀ᵐ w ∂P, ∀ t, Z t w = X t w)
    (d c : ℝ) (ν U : Measure ℝ) (φ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d ν φ) (hc : 0 < c)
    (hpos : ∀ b, 0 < b → 0 < φ b)
    (hScalar : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, Real.exp (-b*X t w) ∂P) = Real.exp (-(t:ℝ)*(c*φ b)))
    (hU : ∀ b : ℝ, 0 < b →
      (∫⁻ h, ENNReal.ofReal (Real.exp (-b*h)) ∂U) = (ENNReal.ofReal (φ b))⁻¹)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (Zleft : NNReal → Ω → ℝ) (hLeft : IsLeftLimitVersion P Z Zleft) :
    (let D : Ω → WithTop NNReal := fun _ => ⊤
     P {w | PassageFinite X D x w ∧ y < passageOvershoot X D x w}) =
      ∫⁻ h in Icc 0 x, ν (Ioi (y+x-h)) ∂U := by
  classical
  let D : Ω → WithTop NNReal := fun _ => ⊤
  have hK : IsKilledSubordinator P Z D 0 := unkilledSubordinatorHasInfiniteLifetimeV1 P Z hZ
  obtain ⟨V,hV⟩ := canonicalKilledPotentialFamilyV1 P Z D 0 hK
  have hTc := scaleUnkilledLaplaceTripletByPositiveRateV1 d c ν φ hT hc
  let f (b : ℝ) := c*φ b
  have hZLaw (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
      (∫ w, Real.exp (-b*Z t w) ∂P) = Real.exp (-(t:ℝ)*(f b-0)) := by
    rw [sub_zero,← hScalar t b hb]
    apply integral_congr_ae
    filter_upwards [hEq] with w hw
    rw [hw t]
  have hUV : U = ENNReal.ofReal c • V 0 := by
    apply measureEqOfFinitePositiveLaplace
    · intro b hb
      rw [hU b hb]
      exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hpos b hb))
    · intro b hb
      rw [hU b hb,lintegral_smul_measure,
        killedPotential_laplaceTransform P Z D 0 (c*d) _ f hK hTc hZLaw V hV 0 le_rfl b hb.le,zero_add,smul_eq_mul]
      dsimp only [f]
      rw [← ENNReal.ofReal_inv_of_pos (hpos b hb),← ENNReal.ofReal_inv_of_pos (mul_pos hc (hpos b hb)),
        ← ENNReal.ofReal_mul hc.le]
      congr 1
      field_simp [hc.ne',(hpos b hb).ne']
  have hEvent : P {w | PassageFinite X D x w ∧ y < passageOvershoot X D x w} =
        P {w | PassageFinite Z D x w ∧ y < passageOvershoot Z D x w} := by
    apply measure_congr
    filter_upwards [hEq] with w hw
    change (PassageFinite X D x w ∧ y < passageOvershoot X D x w) =
           (PassageFinite Z D x w ∧ y < passageOvershoot Z D x w)
    have he : strictUpcrossing Z D x w = strictUpcrossing X D x w := by
      simp only [strictUpcrossing,hw]
    simp only [PassageFinite,passageOvershoot,passageFiniteTime,he,hw]
  change P {w | PassageFinite X D x w ∧ y < passageOvershoot X D x w} = _
  rw [hEvent,killedSubordinatorPositiveOvershootTailRenewalKernelV1 P Z Zleft D 0 (c*d)
    (ENNReal.ofReal c • ν) f hK hTc hZLaw hLeft V hV x y hx hy,hUV,
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  have hm : Measurable (fun h : ℝ => ν (Ioi (y+x-h))) := by
    apply Monotone.measurable
    intro a b hab
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  simp_rw [Measure.smul_apply,smul_eq_mul]
  rw [lintegral_const_mul _ hm]
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem pureAscendingScaledMarginalLaplaceFromBoundaryV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X H : NNReal → Ω → ℝ) (D : NNReal → Ω → WithTop NNReal)
    (hXm : ∀ t, Measurable (X t)) (φ : ℝ → ℝ) (k ψ : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (hk0 : k 0 = 0) (hk : ∀ ξ, (c:ℂ)*k ξ = ψ ξ)
    (hX : ∀ (t : NNReal) (ξ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(ξ*X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t:ℝ):ℂ)*ψ ξ))
    (hH : ∀ (r : NNReal) (ξ : ℝ),
      (∫ w, if D r w = ⊤ then 0 else Complex.exp (Complex.I*(ξ:ℂ)*(H r w:ℂ)) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ)*k ξ))
    (hLap : ∀ (r : NNReal) (b : ℝ), 0 ≤ b →
      (∫ w, if D r w = ⊤ then 0 else Real.exp (-b*H r w) ∂P) = Real.exp (-(r:ℝ)*φ b)) :
    (∀ r : NNReal, ∀ᵐ w ∂P, D r w ≠ ⊤) ∧
      ∀ (t : NNReal) (b : ℝ), 0 ≤ b →
        (∫ w, Real.exp (-b*X t w) ∂P) = Real.exp (-(t:ℝ)*(c*φ b)) := by
  classical
  have hAlive (r : NNReal) : ∀ᵐ w ∂P, D r w ≠ ⊤ := by
    let f (w : Ω) : ℝ := if D r w = ⊤ then 0 else 1
    have h0 := hH r 0
    have he : (∫ w, (f w : ℂ) ∂P) =
        ∫ w, (if D r w = ⊤ then 0 else Complex.exp (Complex.I*((0:ℝ):ℂ)*(H r w:ℂ))) ∂P := by
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw : D r w = ⊤ <;> simp [f,hw]
    rw [← he,integral_complex_ofReal,hk0] at h0
    have hReal : ∫ w, f w ∂P = 1 := by
      apply Complex.ofReal_injective
      simpa using h0
    have hi : Integrable f P := by
      by_contra h
      rw [integral_undef h] at hReal
      norm_num at hReal
    have hDiff : (∫ w, 1 - f w ∂P) = 0 := by
      rw [integral_sub (integrable_const _) hi,hReal,integral_const]; simp
    have hAE := (integral_eq_zero_iff_of_nonneg_ae (f := fun w => 1-f w) (by
      filter_upwards with w; dsimp only [f]; split_ifs <;> norm_num) ((integrable_const _).sub hi)).mp hDiff
    filter_upwards [hAE] with w hw hBad
    change 1-f w = 0 at hw
    simp [f,hBad] at hw
  refine ⟨hAlive,?_⟩
  intro t b hb
  let r : NNReal := (t:ℝ).toNNReal * c.toNNReal
  have hr : (r:ℝ) = (t:ℝ)*c := by simp [r,Real.coe_toNNReal _ hc.le]
  have hR (a : ℝ) (ha : 0 ≤ a) : (∫ w, Real.exp (-a*H r w) ∂P) = Real.exp (-(r:ℝ)*φ a) := by
    rw [← hLap r a ha]
    apply integral_congr_ae
    filter_upwards [hAlive r] with w hw
    simp [hw]
  have hInt : Integrable (fun w => Real.exp (-H r w)) P := by
    by_contra hn
    have h1 := hR 1 zero_le_one
    simp only [neg_one_mul] at h1
    rw [integral_undef hn] at h1
    exact (Real.exp_ne_zero _) h1.symm
  have hHm : AEMeasurable (H r) P := by
    have h := (Real.measurable_log.comp_aemeasurable hInt.aestronglyMeasurable.aemeasurable).neg
    refine h.congr ?_
    filter_upwards with w
    change -(Real.log (Real.exp (-(H r w)))) = H r w
    simp
  have hTransfer : (P.map (X t)) = P.map (H r) := by
    apply Measure.ext_of_charFun
    funext ξ
    rw [charFun_apply_real,charFun_apply_real,integral_map (hXm t).aemeasurable (by fun_prop),
      integral_map hHm (by fun_prop)]
    have hH' : (∫ w, Complex.exp (Complex.I*(ξ:ℂ)*(H r w:ℂ)) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ)*k ξ) := by
      rw [← hH r ξ]
      apply integral_congr_ae
      filter_upwards [hAlive r] with w hw
      simp [hw]
    calc
      _ = ∫ w, Complex.exp (Complex.I * (↑(ξ*X t w):ℂ)) ∂P := by
        apply integral_congr_ae; filter_upwards with w
        congr 1; push_cast; ring
      _ = _ := hX t ξ
      _ = Complex.exp (-(↑(r:ℝ):ℂ)*k ξ) := by rw [← hk ξ,hr]; push_cast; congr 1; ring
      _ = _ := by
        rw [← hH']
        apply integral_congr_ae; filter_upwards with w
        congr 1; push_cast; ring
  have hU : (∫ w, Real.exp (-b*X t w) ∂P) = ∫ w, Real.exp (-b*H r w) ∂P := by
    let g (x : ℝ) := Real.exp (-b*x)
    have hg : Measurable g := by dsimp [g]; fun_prop
    calc
      _ = ∫ y, g y ∂P.map (X t) := (integral_map (hXm t).aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ y, g y ∂P.map (H r) := by rw [hTransfer]
      _ = _ := integral_map hHm hg.aestronglyMeasurable
  rw [hU,hR b hb,hr]
  congr 1; ring
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem pureFactorNormalizationForScaledHeightV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (ψ k : ℝ → ℂ) (c : ℝ)
    (hNZ : ∃ ξ, ψ ξ ≠ 0)
    (hX : ∀ (t : NNReal) (ξ : ℝ), (∫ w, Complex.exp (Complex.I * (↑(ξ*X t w):ℂ)) ∂P)
      = Complex.exp (-(↑(t:ℝ):ℂ)*ψ ξ))
    (A : Set Ω) (hA : P A = ENNReal.ofReal (Real.exp (-c)))
    (hn : ∀ ξ : ℝ, k ξ*(c:ℂ)=ψ ξ) :
    0 < c ∧ k 0 = 0 ∧ ∀ ξ : ℝ, (c:ℂ)*k ξ = ψ ξ := by
  have h0 : 0 ≤ c := by
    have h := measure_mono (μ:=P) (subset_univ A)
    rw [hA,measure_univ] at h
    have he : Real.exp (-c) ≤ 1 := by simpa only [ENNReal.ofReal_le_one] using h
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp he)
  have hc : 0 < c := by
    by_contra hnpos
    have he : c = 0 := le_antisymm (le_of_not_gt hnpos) h0
    obtain ⟨ξ,hξ⟩ := hNZ
    exact hξ (by simpa [he] using (hn ξ).symm)
  have hp : ψ 0 = 0 := by
    apply complexExponentialSemigroupParameterUniqueV1
    intro r hr
    have h := hX r.toNNReal 0
    simpa [Real.coe_toNNReal _ hr] using h.symm
  refine ⟨hc,?_,fun ξ => (mul_comm _ _).trans (hn ξ)⟩
  have h := (hn 0).trans hp
  exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast hc.ne')
open Set MeasureTheory ProbabilityTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private theorem reflectedSubordinatorMaximumAlwaysZeroV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hMon : ∀ᵐ w ∂P, Monotone (fun t => X t w)) :
    ∀ᵐ w ∂P, ∀ t : NNReal, runningMaximum (fun s w => -X s w) t w = 0 := by
  filter_upwards [hX.2.1,hMon] with w h0 hm t
  let S := (fun s : NNReal => -X s w) '' Icc 0 t
  have hmem : (0:ℝ) ∈ S := ⟨0,⟨le_rfl,zero_le⟩,by simp [h0]⟩
  have hb : ∀ y ∈ S, y ≤ 0 := by
    rintro y ⟨s,hs,rfl⟩
    have h := hm (show (0:NNReal) ≤ s from zero_le)
    change X 0 w ≤ X s w at h
    rw [h0] at h
    exact neg_nonpos.mpr h
  exact le_antisymm (csSup_le ⟨0,hmem⟩ hb) (le_csSup ⟨0,hb⟩ hmem)

private theorem downwardFactorConstantForIncreasingRealLevyV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hMon : ∀ᵐ w ∂P, Monotone (fun t => X t w))
    (D : NNReal → Ω → NNReal) (k : ℂ → ℂ)
    (hDown : ∀ t : NNReal, ∀ ξ : ℝ,
      (∫ w, let u := inverseLocalTime D t w
        if u = ⊤ then 0 else Complex.exp (-(Complex.I*(ξ:ℂ))*
          (runningMaximum (fun t w => -X t w) (u.untopD 0) w : ℂ)) ∂P) =
        Complex.exp (-(↑(t:ℝ):ℂ)*k (Complex.I*(ξ:ℂ))))
    (hLaw : ∀ t : NNReal,
      (∫ w, (if inverseLocalTime D t w = ⊤ then (0:ℝ) else 1) ∂P) =
        Real.exp (-(t:ℝ)*(k 0).re)) :
    (∀ ξ : ℝ, k (Complex.I*(ξ:ℂ)) = ((k 0).re : ℂ)) ∧
    ∀ t : NNReal, P {w | inverseLocalTime D t w ≠ ⊤} = ENNReal.ofReal (Real.exp (-(t:ℝ)*(k 0).re)) := by
  classical
  have hMax := reflectedSubordinatorMaximumAlwaysZeroV1 P X hX hMon
  constructor
  · intro ξ
    apply complexExponentialSemigroupParameterUniqueV1
    intro r hr
    let t := r.toNNReal
    let f (w : Ω) : ℝ := if inverseLocalTime D t w = ⊤ then 0 else 1
    have hImp := hDown t ξ
    have h : (∫ w, (f w : ℂ) ∂P) = Complex.exp (-(↑(t:ℝ):ℂ)*k (Complex.I*(ξ:ℂ))) := by
      refine Eq.trans ?_ hImp
      apply integral_congr_ae
      filter_upwards [hMax] with w hw
      simp only [f,hw,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
      split_ifs <;> simp
    rw [integral_complex_ofReal,show (∫ w, f w ∂P) = _ from hLaw t,Complex.ofReal_exp] at h
    push_cast at h
    simpa only [t,Real.coe_toNNReal _ hr] using h.symm
  · intro t
    let A := {w | inverseLocalTime D t w ≠ ⊤}
    let f (w : Ω) : ℝ := if inverseLocalTime D t w = ⊤ then 0 else 1
    have hF : (∫ w, f w ∂P) = Real.exp (-(t:ℝ)*(k 0).re) := hLaw t
    have hi : Integrable f P := by
      by_contra hn
      rw [integral_undef hn] at hF
      exact (Real.exp_ne_zero _) hF.symm
    let g := hi.aestronglyMeasurable.mk f
    have hg : Measurable g := hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let B := {w | g w = 1}
    have hm : MeasurableSet B := measurableSet_eq_fun hg measurable_const
    have hAE := hi.aestronglyMeasurable.ae_eq_mk
    have hB : P A = P B := measure_congr (by
      filter_upwards [hAE] with w hw
      change f w = g w at hw
      change (inverseLocalTime D t w ≠ ⊤) = (g w = 1)
      rw [← hw]; by_cases h : inverseLocalTime D t w = ⊤ <;> simp [f,h])
    have h' : (∫⁻ w, ENNReal.ofReal (f w) ∂P) = ENNReal.ofReal (Real.exp (-(t:ℝ)*(k 0).re)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards with w; dsimp [f]; split_ifs <;> norm_num),hF]
    change P A = _
    rw [hB,← h']
    calc
      P B = ∫⁻ w, B.indicator (fun _ => (1:ENNReal)) w ∂P := (lintegral_indicator_one hm).symm
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hAE] with w hw
        change f w = g w at hw
        by_cases hh : inverseLocalTime D t w = ⊤
        · have he : w ∉ B := by change g w ≠ 1; rw [← hw]; simp [f,hh]
          simp [indicator_of_notMem he,f,hh]
        · have he : w ∈ B := by change g w = 1; rw [← hw]; simp [f,hh]
          simp [indicator_of_mem he,f,hh]
open MeasureTheory Kyprianou.Ch06 Kyprianou.Ch05 Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
private theorem ascendingHeightOwnKernelForIncreasingCaseV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi PiH Uhat : Measure Real)
    (etaUp driftUp : Real) (phiUp : Real → Real)
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hLocalDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hHTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet
      etaUp driftUp PiH phiUp)
    (hAscendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) * phiUp theta))
    (hAscendingExponent : ∀ theta : Real, 0 ≤ theta →
      kappaUp (theta : Complex) = (phiUp theta : Complex))
    (hDescendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) *
        (kappaDown (theta : Complex)).re))
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalization : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    (hDescendingPotential : ∀ B : Set Real, MeasurableSet B →
      Uhat B =
        ∫⁻ t : Real in Set.Ici 0,
          P {omega | let tau :=
              Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal t) omega
            tau ≠ ⊤ ∧
              Kyprianou.Ch06.runningMaximum
                (fun s w => -X s w) (tau.untopD 0) omega ∈ B}
          ∂volume)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ r : ℝ in Set.Ici 0,
        P {w | let t := inverseLocalTime Lup r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) 
    (hSub : IsSubordinatorProcess P X)
    (hPhi : 0 < phiUp 1)
    (hULap : ∀ b : ℝ, 0 < b → (∫⁻ h, ENNReal.ofReal (Real.exp (-b*h)) ∂U) = (ENNReal.ofReal (phiUp b))⁻¹) :
    ∀ x y : ℝ, 0 < x → 0 < y →
      (let death : Omega → WithTop NNReal := fun _ => ⊤
       P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
         Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w - x}) =
      ∫⁻ h in Set.Icc 0 x, PiH (Set.Ioi (y+x-h)) ∂U := by

  classical
  let c : ℝ := (kappaDown 0).re
  let τ (r : NNReal) (w : Omega) := inverseLocalTime Lup r w
  let H (r : NNReal) (w : Omega) := runningMaximum X ((τ r w).untopD 0) w
  let k (ξ : ℝ) := kappaUp (-(Complex.I*(ξ:ℂ)))
  have hd0 (t : NNReal) : (∫ w, (if inverseLocalTime Ldown t w = ⊤ then (0:ℝ) else 1) ∂P) =
      Real.exp (-(t:ℝ)*c) := by simpa [c] using hDescendingLaw t 0 le_rfl
  obtain ⟨hDown,hSurvive⟩ := downwardFactorConstantForIncreasingRealLevyV1 P X hX hSub.2 Ldown
    kappaDown hDownCharacteristic hd0
  have hA : P {w | inverseLocalTime Ldown 1 w ≠ ⊤} = ENNReal.ofReal (Real.exp (-c)) := by
    simpa [c] using hSurvive 1
  obtain ⟨hc,hk0,hk⟩ := pureFactorNormalizationForScaledHeightV1 P X Psi k c
    (noncompoundCharacteristicExponentNotZeroV1 P X hX hNonCompound Psi hPsi) hPsi _ hA (fun ξ => by
      simpa only [k,← hDown ξ,c] using hWienerHopfNormalization ξ)
  obtain ⟨_,hlaw⟩ := pureAscendingScaledMarginalLaplaceFromBoundaryV1 P X H τ hX.1 phiUp k Psi c hc
    hk0 hk hPsi hUpCharacteristic hAscendingLaw
  have h0 : phiUp 0 = 0 := by
    have h := hlaw 1 0 le_rfl
    have he : Real.exp 0 = Real.exp (-(c*phiUp 0)) := by simpa using h
    have he' := Real.exp_injective he
    exact (mul_eq_zero.mp (by linarith : c*phiUp 0=0)).resolve_left hc.ne'
  have he : etaUp = 0 := by
    have h := hHTriplet.2.2.2.2 0 le_rfl
    simpa using h.symm.trans h0
  subst etaUp
  have hp (b : ℝ) (hb : 0 < b) : 0 < phiUp b :=
    Kyprianou.Ch05.nonzeroUnkilledLaplaceExponentPositiveV1 driftUp PiH phiUp hHTriplet hPhi b hb
  let Z (t : NNReal) (w : Omega) := if t = 0 then 0 else X t w
  have hZ := Kyprianou.Ch06.Bridges.subordinatorToPublished P X hSub
  have hEq : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hX.2.1] with w hw t
    by_cases ht : t = 0 <;> simp [Z,ht,hw]
  let Zleft (t : NNReal) (w : Omega) := Function.leftLim (fun s => Z s w) t
  have hL : Kyprianou.Ch05.IsLeftLimitVersion P Z Zleft := by
    filter_upwards [hZ.2] with w hw t _
    exact hw.tendsto_leftLim t
  intro x y hx hy
  exact pureOriginalKernelFromScaledHeightExponentV1 P X hSub Z hZ hEq driftUp c PiH U phiUp
    hHTriplet hc hp hlaw hULap x y hx hy Zleft hL
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem actualAscendingHeightExponentPositiveFromNoncompoundV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi PiH Uhat : Measure Real)
    (etaUp driftUp : Real) (phiUp : Real → Real)
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hLocalDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hHTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet
      etaUp driftUp PiH phiUp)
    (hAscendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) * phiUp theta))
    (hAscendingExponent : ∀ theta : Real, 0 ≤ theta →
      kappaUp (theta : Complex) = (phiUp theta : Complex))
    (hDescendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) *
        (kappaDown (theta : Complex)).re))
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalization : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    (hDescendingPotential : ∀ B : Set Real, MeasurableSet B →
      Uhat B =
        ∫⁻ t : Real in Set.Ici 0,
          P {omega | let tau :=
              Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal t) omega
            tau ≠ ⊤ ∧
              Kyprianou.Ch06.runningMaximum
                (fun s w => -X s w) (tau.untopD 0) omega ∈ B}
          ∂volume)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ r : ℝ in Set.Ici 0,
        P {w | let t := inverseLocalTime Lup r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) :
    ∀ b : ℝ, 0 < b → 0 < phiUp b := by
  classical
  have positiveLadderExponentOfNontrivialBoundaryV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : NNReal → Set Ω) (H : NNReal → Ω → ℝ)
      (a : ℝ) (k : ℝ → ℂ) (ha : 0 ≤ a)
      (hNonzero : ∃ ξ, k ξ ≠ 0)
      (hHeight : ∀ t : NNReal, ∀ᵐ w ∂P, 0 ≤ H t w)
      (hReal : ∀ t : NNReal, (∫ w, if w ∈ A t then Real.exp (-H t w) else 0 ∂P) =
        Real.exp (-(t : ℝ)*a))
      (hComplex : ∀ t : NNReal, ∀ ξ : ℝ,
        (∫ w, if w ∈ A t then Complex.exp (Complex.I * (ξ : ℂ) * (H t w : ℂ)) else 0 ∂P) =
          Complex.exp (-(↑(t : ℝ) : ℂ)*k ξ)) : 0 < a := by
    by_contra hn
    have ha0 : a = 0 := le_antisymm (le_of_not_gt hn) ha
    obtain ⟨ξ,hξ⟩ := hNonzero
    apply hξ
    symm
    apply complexExponentialSemigroupParameterUniqueV1
    intro r hr
    let t := r.toNNReal
    let f (w : Ω) := if w ∈ A t then Real.exp (-H t w) else 0
    have hIf : (∫ w, f w ∂P) = 1 := by simpa [f, ha0] using hReal t
    have hf : Integrable f P := by
      by_contra h
      rw [integral_undef h] at hIf
      norm_num at hIf
    have hs : ∀ᵐ w ∂P, 0 ≤ 1 - f w := by
      filter_upwards [hHeight t] with w hw
      by_cases hA : w ∈ A t
      · simp only [f,hA, if_true, sub_nonneg]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
      · simp [f,hA]
    have hInt : (∫ w, 1-f w ∂P) = 0 := by
      rw [integral_sub (integrable_const _) hf, integral_const, hIf]
      simp
    have hh := (integral_eq_zero_iff_of_nonneg_ae hs ((integrable_const (1 : ℝ)).sub hf)).mp hInt
    have hAH : ∀ᵐ w ∂P, w ∈ A t ∧ H t w = 0 := by
      filter_upwards [hh] with w hw
      change 1-f w = 0 at hw
      by_cases hm : w ∈ A t
      · have hf1 : Real.exp (-H t w) = Real.exp 0 := by
          simp only [f,hm,if_true] at hw
          rw [Real.exp_zero]
          linarith
        exact ⟨hm, neg_eq_zero.mp (Real.exp_injective hf1)⟩
      · simp [f,hm] at hw
    have hC := hComplex t ξ
    have he : (∫ w, if w ∈ A t then Complex.exp (Complex.I * (ξ : ℂ) * (H t w : ℂ)) else 0 ∂P) = 1 := by
      calc
        _ = ∫ _w : Ω, (1 : ℂ) ∂P := by
          apply integral_congr_ae
          filter_upwards [hAH] with w hw
          simp [hw.1,hw.2]
        _ = _ := by simp
    rw [he] at hC
    simpa [t, Real.coe_toNNReal _ hr] using hC
  classical
  let τ (r : NNReal) (w : Omega) := inverseLocalTime Lup r w
  let H (r : NNReal) (w : Omega) := runningMaximum X ((τ r w).untopD 0) w
  let A (r : NNReal) := {w | τ r w ≠ ⊤}
  let Fv (r : NNReal) (w : Omega) := if w ∈ A r then Real.exp (-(H r w)) else 0
  have hH (r : NNReal) : ∀ᵐ w ∂P, 0 ≤ H r w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hpath
    let t := (τ r w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun s => X s w) (fun s => (hpath s).1) (fun s => by
        rcases (hpath s).2 with (rfl | h)
        · exact ⟨X 0 w,by simp⟩
        · exact h) t
    have hBound : BddAbove ((fun s => X s w) '' Icc 0 t) :=
      ⟨b,fun y ⟨s,hs,hy⟩ => hy ▸ hb ⟨⟨s,hs⟩,rfl⟩⟩
    change 0 ≤ runningMaximum X t w
    rw [← h0]
    exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hF (r : NNReal) : (∫ w, Fv r w ∂P) = Real.exp (-(r:ℝ)*phiUp 1) := by
    simpa only [Fv,A,mem_setOf_eq,τ,H,ite_not,neg_one_mul] using hAscendingLaw r 1 zero_le_one
  have ha0 : 0 ≤ phiUp 1 := by
    obtain ⟨he,hd,_,_,h⟩ := hHTriplet
    rw [h 1 zero_le_one]
    have hi : 0 ≤ ∫ z in Ioi 0, 1-Real.exp (-(1:ℝ)*z) ∂PiH := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := PiH) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp; exact (le_of_lt hz)))
    linarith
  have hk : ∃ ξ : ℝ, kappaUp (-(Complex.I*(ξ:ℂ))) ≠ 0 := by
    obtain ⟨ξ,hξ⟩ := noncompoundCharacteristicExponentNotZeroV1 P X hX hNonCompound Psi hPsi
    exact ⟨ξ,fun h => hξ (by rw [← hWienerHopfNormalization ξ,h,zero_mul])⟩
  have ha : 0 < phiUp 1 := positiveLadderExponentOfNontrivialBoundaryV1 P A H (phiUp 1)
    (fun ξ : ℝ => kappaUp (-(Complex.I*(ξ:ℂ)))) ha0 hk hH (fun t => by
      calc
        _ = ∫ w, Fv t w ∂P := by
          apply integral_congr_ae
          filter_upwards with w
          by_cases hw : w ∈ A t <;> simp [Fv,hw]
        _ = _ := hF t) (fun t ξ => by
      simpa only [A,mem_setOf_eq,τ,H,ite_not] using hUpCharacteristic t ξ)
  intro b hb
  rcases eq_or_lt_of_le hHTriplet.1 with he|he
  · subst etaUp
    exact Kyprianou.Ch05.nonzeroUnkilledLaplaceExponentPositiveV1 driftUp PiH phiUp hHTriplet ha b hb
  · exact he.trans_le (Kyprianou.Ch05.passageExponentGeKillingV1 etaUp driftUp PiH phiUp hHTriplet b hb.le)
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private theorem actualRenewalPotentialEqualsSyntheticHeightPotentialV1
    (eta d : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ) (hT : IsKilledLaplaceTriplet eta d ν φ)
    (hpos : 0 < φ 1)
    (U : Measure ℝ) (hU : ∀ b : ℝ, 0 < b →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂U) = (ENNReal.ofReal (φ b))⁻¹) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hp : IsProbabilityMeasure P), letI : IsProbabilityMeasure P := hp
        ∃ (Y : NNReal → Ω → ℝ) (D : Ω → WithTop NNReal) (V : ℝ → Measure ℝ),
          IsKilledSubordinator P Y D eta ∧ IsKilledPotentialFamily P Y D V ∧
          (∀ (t : NNReal) (β : ℝ), 0 ≤ β →
            (∫ w, Real.exp (-β * Y t w) ∂P) = Real.exp (-(t : ℝ)*(φ β-eta))) ∧
          V 0 = U ∧ ∀ b : ℝ, 0 < b → 0 < φ b := by
  obtain ⟨Ω,m,P,hp,Y,D,V,hK,hV,hLap⟩ :=
    syntheticKilledHeightPotentialFamilyForTripletV1 eta d ν φ hT
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hp
  have hφ (b : ℝ) (hb : 0 < b) : 0 < φ b := by
    rcases eq_or_lt_of_le hT.1 with he|he
    · subst eta
      exact nonzeroUnkilledLaplaceExponentPositiveV1 d ν φ hT hpos b hb
    · exact he.trans_le (passageExponentGeKillingV1 eta d ν φ hT b hb.le)
  refine ⟨Ω,m,P,hp,Y,D,V,hK,hV,hLap,?_,hφ⟩
  symm
  apply measureEqOfFinitePositiveLaplace
  · intro b hb
    rw [hU b hb]
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hφ b hb))
  · intro b hb
    rw [hU b hb,killedPotential_laplaceTransform P Y D eta d ν φ hK hT hLap V hV 0 le_rfl b hb.le,zero_add]
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

private theorem positiveOvershootEventLawsFromStoppedLaplaceTestsV1
    {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure S) [IsProbabilityMeasure Q]
    (A : Set Ω) (B : Set S) (f : Ω → ℝ) (g : S → ℝ)
    (hf : AEMeasurable f P) (hg : AEMeasurable g Q)
    (hfp : ∀ᵐ w ∂P.restrict A, 0 ≤ f w) (hgp : ∀ᵐ w ∂Q.restrict B, 0 ≤ g w)
    (h : ∀ b : ℝ, 0 < b →
      (∫ w in A, Real.exp (-b*f w) ∂P) = ∫ w in B, Real.exp (-b*g w) ∂Q) :
    ∀ y : ℝ, P {w | w ∈ A ∧ y < f w} = Q {w | w ∈ B ∧ y < g w} := by
  classical
  let M := (P.restrict A).map f
  let N := (Q.restrict B).map g
  have hfa := hf.mono_measure (Measure.restrict_le_self (μ:=P) (s:=A))
  have hga := hg.mono_measure (Measure.restrict_le_self (μ:=Q) (s:=B))
  have hpos : ∀ᵐ z ∂M, 0 ≤ z :=
    (ae_map_iff hfa (measurableSet_le measurable_const measurable_id)).mpr hfp
  have hint {T : Type} [MeasurableSpace T] (R : Measure T) [IsFiniteMeasure R]
      (v : T → ℝ) (hm : AEMeasurable v R) (hp : ∀ᵐ w ∂(R), 0 ≤ v w) (b : ℝ) (hb : 0 < b) :
      ENNReal.ofReal (∫ w, Real.exp (-b*v w) ∂(R)) =
        ∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(R.map v) := by
    rw [lintegral_map' ((by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-b*z)))).aemeasurable) hm]
    apply ofReal_integral_eq_lintegral_ofReal
    · apply (integrable_const (1:ℝ)).mono' (((aemeasurable_const.mul hm).exp).aestronglyMeasurable)
      filter_upwards [hp] with w hw
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hw)
    · exact Eventually.of_forall (fun _ => (Real.exp_pos _).le)
  have hMN : M = N := by
    apply finiteHeightMeasureUniqueOfPositiveLaplaceV1 M N hpos
    intro b hb
    rw [← hint (P.restrict A) f hfa hfp b hb,← hint (Q.restrict B) g hga hgp b hb,h b hb]
  intro y
  have h1 := congrArg (fun M : Measure ℝ => M (Ioi y)) hMN
  change (P.restrict A).map f (Ioi y) = (Q.restrict B).map g (Ioi y) at h1
  rw [Measure.map_apply_of_aemeasurable hfa measurableSet_Ioi,Measure.map_apply_of_aemeasurable hga measurableSet_Ioi,
    Measure.restrict_apply₀ (hfa.nullMeasurableSet_preimage measurableSet_Ioi),
    Measure.restrict_apply₀ (hga.nullMeasurableSet_preimage measurableSet_Ioi)] at h1
  have hA : {w | w ∈ A ∧ y < f w} = (f ⁻¹' Ioi y) ∩ A := by ext w; simp [and_comm]
  have hB : {w | w ∈ B ∧ y < g w} = (g ⁻¹' Ioi y) ∩ B := by ext w; simp [and_comm]
  rw [hA,hB]
  exact h1

private theorem conditionalRenewalKernelFromOwnWeightedOvershootV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (f : Ω → ℝ) (hm : AEMeasurable f P)
    (hn : ∀ᵐ w ∂P.restrict A, 0 ≤ f w)
    (eta d : ℝ) (ν U : Measure ℝ) (φ : ℝ → ℝ) (hT : IsKilledLaplaceTriplet eta d ν φ)
    (hp : 0 < φ 1) (hU : ∀ b : ℝ, 0 < b →
      (∫⁻ h, ENNReal.ofReal (Real.exp (-b*h)) ∂U) = (ENNReal.ofReal (φ b))⁻¹)
    (x : ℝ) (hx : 0 < x)
    (hOrg : ∀ b : ℝ, 0 < b → (∫ w in A, Real.exp (-b*f w) ∂P) =
      φ b * (∫ h in Ioi x, Real.exp (-b*(h-x)) ∂U)) :
    ∀ y : ℝ, 0 < y → P {w | w ∈ A ∧ y < f w} =
      ∫⁻ h in Icc 0 x, ν (Ioi (y+x-h)) ∂U := by
  classical
  obtain ⟨S,m,Q,hq,Y,D,V,hK,hV,hLap,hEq,hPos⟩ :=
    actualRenewalPotentialEqualsSyntheticHeightPotentialV1 eta d ν φ hT hp U hU
  letI : MeasurableSpace S := m
  letI : IsProbabilityMeasure Q := hq
  let Yleft (t : NNReal) (w : S) := Function.leftLim (fun s => Y s w) t
  have hL : IsLeftLimitVersion Q Y Yleft := by
    filter_upwards [hK.1.2] with w hw t _
    exact hw.tendsto_leftLim t
  obtain ⟨hb,hg⟩ := Kyprianou.Ch05.WorkerF.killedOvershootAE Q Y D eta x hK hx.le
  have hgp : ∀ᵐ w ∂Q.restrict {w | PassageFinite Y D x w}, 0 ≤ passageOvershoot Y D x w := by
    apply (ae_restrict_iff₀ ((hg.mono_measure Measure.restrict_le_self).nullMeasurableSet_preimage measurableSet_Ici)).mpr
    filter_upwards [killedPassageBoundaryAEV1 Q Y Yleft D eta d ν φ hK hT hLap hL x hx] with w hw hh
    exact (hw hh).1
  intro y hy
  have hcompare := positiveOvershootEventLawsFromStoppedLaplaceTestsV1 P Q A
      {w | PassageFinite Y D x w} f (passageOvershoot Y D x) hm hg hn hgp (by
    intro b hβ
    rw [hOrg b hβ,killedHeightOvershootUnconditionalTransformAtPositiveExponentV1 Q Y D eta d ν φ V
      hK hT hLap hV b x hβ.le hx.le (hPos b hβ),hEq]) y
  rw [hcompare,← hEq]
  exact killedSubordinatorPositiveOvershootTailRenewalKernelV1 Q Y Yleft D eta d ν φ hK hT hLap hL V hV x y hx hy
open Set Filter MeasureTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem originalUnkilledStrictPassageOvershootFromEntranceV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (x : ℝ)
    (T : Ω → WithTop NNReal) (hT : T = firstEntranceTime X 0 (Ioi x))
    (hmT : AEMeasurable T P)
    (hmH : AEMeasurable (fun w => X ((T w).untopD 0) w) P)
    (hLow : ∀ᵐ w ∂P, T w ≠ ⊤ → x ≤ X ((T w).untopD 0) w) :
    let D : Ω → WithTop NNReal := fun _ => ⊤
    let A := {w | PassageFinite X D x w}
    let f := passageOvershoot X D x
    AEMeasurable f P ∧ (∀ᵐ w ∂P.restrict A, 0 ≤ f w) ∧
      ∀ (U : Measure ℝ) (k b : ℝ),
        (∫ w, if T w = ⊤ then (0 : ℝ) else Real.exp (-b * X ((T w).untopD 0) w) ∂P) =
          k * (∫ h in Ioi x, Real.exp (-b*h) ∂U) →
        (∫ w in A, Real.exp (-b*f w) ∂P) = k * (∫ h in Ioi x, Real.exp (-b*(h-x)) ∂U) := by
  classical
  let D : Ω → WithTop NNReal := fun _ => ⊤
  let A := {w | PassageFinite X D x w}
  let f := passageOvershoot X D x
  have hE (w : Ω) : strictUpcrossing X D x w = T w := by
    rw [hT]
    change sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
      {t | 0 < t ∧ (t:WithTop NNReal) < ⊤ ∧ x < X t w}) = _
    unfold firstEntranceTime
    congr 1
    apply congrArg
    ext u
    simp [mem_Ioi,WithTop.coe_lt_top]
    exact fun _ _ => WithTop.coe_lt_top _
  have hA (w : Ω) : w ∈ A ↔ T w ≠ ⊤ := by simp only [A,mem_setOf_eq,PassageFinite,hE]
  have hF (w : Ω) : f w = X ((T w).untopD 0) w-x := by
    simp only [f,passageOvershoot,passageFiniteTime,hE]
  have hAeq : A = {w | T w ≠ ⊤} := Set.ext hA
  have hAm : NullMeasurableSet A P := by
    rw [hAeq]
    exact hmT.nullMeasurable (measurableSet_singleton ⊤).compl
  change AEMeasurable f P ∧ (∀ᵐ w ∂P.restrict A, 0 ≤ f w) ∧ _
  refine ⟨(hmH.sub aemeasurable_const).congr (Eventually.of_forall (fun w => (hF w).symm)),?_,?_⟩
  · filter_upwards [hLow.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem₀ hAm] with w hw ha
    change 0 ≤ f w
    rw [hF]
    exact sub_nonneg.mpr (hw ((hA w).mp ha))
  · intro U k b h
    have hshift : (∫ w in A, Real.exp (-b*f w) ∂P) =
        Real.exp (b*x) * (∫ w, if T w = ⊤ then (0:ℝ) else Real.exp (-b*X ((T w).untopD 0) w) ∂P) := by
      rw [← integral_indicator₀ hAm,← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro w
      change A.indicator (fun z => Real.exp (-b*f z)) w =
        Real.exp (b*x) * (if T w = ⊤ then 0 else Real.exp (-b * X ((T w).untopD 0) w))
      by_cases hw : T w = ⊤
      · simp [Set.indicator_of_notMem (fun hwA => (hA w).mp hwA hw),hw]
      · rw [Set.indicator_of_mem ((hA w).mpr hw),if_neg hw,hF,← Real.exp_add]
        congr 1 <;> ring
    have htail : (∫ z in Ioi x, Real.exp (-b*(z-x)) ∂U) =
        Real.exp (b*x) * (∫ z in Ioi x, Real.exp (-b*z) ∂U) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      change Real.exp (-b*(z-x)) = Real.exp (b*x) * Real.exp (-b*z)
      rw [← Real.exp_add]
      congr 1 <;> ring
    rw [hshift,h,htail]
    ring
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi PiH Uhat : Measure Real)
    (etaUp driftUp : Real) (phiUp : Real → Real)
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hLocalDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hHTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet
      etaUp driftUp PiH phiUp)
    (hAscendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) * phiUp theta))
    (hAscendingExponent : ∀ theta : Real, 0 ≤ theta →
      kappaUp (theta : Complex) = (phiUp theta : Complex))
    (hDescendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) *
        (kappaDown (theta : Complex)).re))
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalization : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    (hDescendingPotential : ∀ B : Set Real, MeasurableSet B →
      Uhat B =
        ∫⁻ t : Real in Set.Ici 0,
          P {omega | let tau :=
              Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal t) omega
            tau ≠ ⊤ ∧
              Kyprianou.Ch06.runningMaximum
                (fun s w => -X s w) (tau.untopD 0) omega ∈ B}
          ∂volume)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ r : ℝ in Set.Ici 0,
        P {w | let t := inverseLocalTime Lup r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) :
    ∀ x y : ℝ, 0 < x → 0 < y →
      (let death : Omega → WithTop NNReal := fun _ => ⊤
       P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
         Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w - x}) =
      ∫⁻ h in Set.Icc 0 x, PiH (Set.Ioi (y+x-h)) ∂U := by
  classical
  have hPhi := actualAscendingHeightExponentPositiveFromNoncompoundV1 P X F Lup Ldown
    b sigma2 Pi PiH Uhat etaUp driftUp phiUp Psi kappaUp kappaDown hX hNonCompound hXTriplet
    hLocalUp hLocalDown hHTriplet hAscendingLaw hAscendingExponent hDescendingLaw hPsi
    hUpCharacteristic hDownCharacteristic hWienerHopfNormalization hDescendingPotential U hU
  have hULap := actualScalarRenewalPotentialLaplaceFromTimeTestsV1 P X F Lup hX hLocalUp
    phiUp hAscendingLaw U hU
  have hULap' (a : ℝ) (ha : 0 < a) := hULap a ha.le
  by_cases hSub : IsSubordinatorProcess P X
  · exact ascendingHeightOwnKernelForIncreasingCaseV1 P X F Lup Ldown
      b sigma2 Pi PiH Uhat etaUp driftUp phiUp Psi kappaUp kappaDown hX hNonCompound hXTriplet
      hLocalUp hLocalDown hHTriplet hAscendingLaw hAscendingExponent hDescendingLaw hPsi
      hUpCharacteristic hDownCharacteristic hWienerHopfNormalization hDescendingPotential U hU
      hSub (hPhi 1 zero_lt_one) hULap'
  · intro x y hx hy
    let D : Omega → WithTop NNReal := fun _ => ⊤
    let A : Set Omega := {w | PassageFinite X D x w}
    let V := passageOvershoot X D x
    let T := firstEntranceTime X 0 (Ioi x)
    obtain ⟨hmT,hmH,hLo⟩ := strictUpperEntranceHeightMeasurableAndAtLeastLevelV1 P X hX x
    obtain ⟨hVm,hVpos,hShift⟩ :=
      originalUnkilledStrictPassageOvershootFromEntranceV1 P X x T rfl hmT hmH hLo
    have hTests (a : ℝ) (ha : 0 < a) :
        (∫ w in A, Real.exp (-a * V w) ∂P) =
        phiUp a * (∫ h in Ioi x, Real.exp (-a*(h-x)) ∂U) := by
      apply hShift U (phiUp a) a
      exact actualLadderWeightedStrictUpperEntranceAtZeroRateV1 P X F Lup hX hLocalUp hSub
        phiUp hAscendingLaw U hU a x ha.le (hPhi a ha)
    change P {w | w ∈ A ∧ y < V w} = _
    exact conditionalRenewalKernelFromOwnWeightedOvershootV1 P A V hVm hVpos
      etaUp driftUp PiH U phiUp hHTriplet (hPhi 1 zero_lt_one) hULap' x hx hTests y hy
