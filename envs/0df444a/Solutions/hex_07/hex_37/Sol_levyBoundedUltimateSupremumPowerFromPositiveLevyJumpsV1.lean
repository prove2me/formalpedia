-- Prove2me | solution 1 for levyBoundedUltimateSupremumPowerFromPositiveLevyJumpsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:37:48.306234+00:00
-- url     : https://prove2.me/submissions/5e1f811f-e323-4910-9a24-7f9b19d1f1cf

import Mathlib
import Theorems.hex_5f.hex_c5.Thm_Kyprianou_Ch07_Bridges_strictExtendedMeanDrift
import Theorems.hex_53.hex_9b.Thm_Kyprianou_Ch07_Bridges_finiteZeroMeanLevyOscillates
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_74.hex_4f.Thm_Kyprianou_Ch07_Bridges_unitResidualUniformHalf
import Theorems.hex_8c.hex_df.Thm_Kyprianou_Ch07_Bridges_countableGridLipschitzMaximalTail
import Theorems.hex_e9.hex_28.Thm_Kyprianou_Ch07_Bridges_integrableOfHalfTailBound
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_1a.hex_81.Thm_Kyprianou_Ch03_submultiplicativeMomentsIffLargeJumpIntegral
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.IdentDistrib
open MeasureTheory Filter Set Finset ProbabilityTheory Kyprianou.Ch01 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private theorem measurableRawPathSupremumFunctionalV1 :
    ∃ M : (NNReal → ℝ) → ℝ, Measurable M ∧ (∀ f, 0 ≤ M f) ∧
      (∀ f c, 0 ≤ c → (∀ t, f t ≤ c) → M f ≤ c) ∧
      ∀ f, (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∃ c, 0 ≤ c ∧ ∀ t, f t ≤ c) → ∀ t, f t ≤ M f := by
  let r (f : NNReal → ℝ) : ENNReal := ⨆ q : ℚ, ENNReal.ofReal (f (Real.toNNReal (q:ℝ)))
  let M (f : NNReal → ℝ) := (r f).toReal
  have hm : Measurable M := ENNReal.measurable_toReal.comp
    (Measurable.iSup fun q : ℚ => (measurable_pi_apply (Real.toNNReal (q:ℝ))).ennreal_ofReal)
  have hr (f : NNReal → ℝ) (c : ℝ) (hc : ∀ t, f t ≤ c) :
      r f ≤ ENNReal.ofReal c := iSup_le fun q => ENNReal.ofReal_le_ofReal (hc _)
  refine ⟨M,hm,fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · intro f c hc hf
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hr f c hf)
    simpa only [M,ENNReal.toReal_ofReal hc] using he
  · intro f hf hb t
    obtain ⟨b,hb,hB⟩ := hb
    have hRfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hr f b hB)
    by_contra! ht
    have he : ∀ᶠ u in nhdsWithin t (Ici t), M f < f u := (hf t).tendsto (eventually_gt_nhds ht)
    obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhdsWithin_iff.mp he
    obtain ⟨q,hqt,hqe⟩ := exists_rat_btwn (show (t:ℝ) < (t:ℝ)+ε by linarith)
    have hq0 : 0 ≤ (q:ℝ) := (NNReal.coe_nonneg t).trans hqt.le
    let u := Real.toNNReal (q:ℝ)
    have hu : (u:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hq0
    have hut : t ≤ u := by exact_mod_cast (show (t:ℝ) ≤ (u:ℝ) by rw [hu]; exact hqt.le)
    have hd : u ∈ Metric.ball t ε := by
      change dist u t < ε
      rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
      linarith
    have hfu : M f < f u := hδ ⟨hd,hut⟩
    have hfu0 : 0 ≤ f u := ENNReal.toReal_nonneg.trans hfu.le
    have hh : ENNReal.ofReal (f u) ≤ r f :=
      le_iSup (fun q : ℚ => ENNReal.ofReal (f (Real.toNNReal (q:ℝ)))) q
    exact hfu.not_ge (by simpa only [M,ENNReal.toReal_ofReal hfu0] using ENNReal.toReal_mono hRfin hh)




private theorem lindleyPolynomialIncrementUpperFromNegativeBoundV1
    (w z K : ℝ) (hw : 0 ≤ w) (hK : 0 ≤ K) (hz : -K ≤ z) (d : ℕ) :
    (max 0 (w+z))^(d+2) ≤
      w^(d+2) + ((d+2:ℕ):ℝ)*w^(d+1)*z + ((d+2:ℕ):ℝ)*K^(d+2) +
      ∑ i ∈ Finset.range (d+1), ((Nat.choose (d+2) i : ℕ):ℝ) * w^i * |z|^(d+2-i) := by
  let c : ℝ := ((d+2:ℕ):ℝ)
  let A (i : ℕ) := ((Nat.choose (d+2) i : ℕ):ℝ) * w^i * |z|^(d+2-i)
  have hc : 0 ≤ c := by positivity
  have hA (i : ℕ) : 0 ≤ A i := by dsimp only [A]; positivity
  have hS : 0 ≤ ∑ i ∈ Finset.range (d+1), A i := Finset.sum_nonneg fun i _ => hA i
  change (max 0 (w+z))^(d+2) ≤
    w^(d+2) + c*w^(d+1)*z + c*K^(d+2) + ∑ i ∈ Finset.range (d+1), A i
  by_cases h : 0 ≤ w+z
  · rw [max_eq_right h]
    have hBinom : (w+z)^(d+2) =
        w^(d+2) + c*w^(d+1)*z +
        ∑ i ∈ Finset.range (d+1), w^i * z^(d+2-i) * ((Nat.choose (d+2) i : ℕ):ℝ) := by
      rw [add_pow,Finset.sum_range_succ,Finset.sum_range_succ]
      rw [show d+2-(d+1)=1 by omega,show d+2-(d+2)=0 by omega]
      rw [show Nat.choose (d+2) (d+1)=d+2 by simpa using Nat.choose_succ_self_right (d+1)]
      simp only [Nat.choose_self,Nat.cast_one,pow_one,pow_zero,mul_one,c]
      ring
    rw [hBinom]
    have hterms : (∑ i ∈ Finset.range (d+1), w^i*z^(d+2-i)*((Nat.choose (d+2) i:ℕ):ℝ))
        ≤ ∑ i ∈ Finset.range (d+1), A i := by
      apply Finset.sum_le_sum
      intro i _
      have hpow : z^(d+2-i) ≤ |z|^(d+2-i) := by
        rw [← abs_pow]
        exact le_abs_self _
      unfold A
      calc
        _ = ((Nat.choose (d+2) i : ℕ):ℝ)*w^i*z^(d+2-i) := by ring
        _ ≤ _ := by gcongr
    linarith [mul_nonneg hc (pow_nonneg hK (d+2))]
  · rw [max_eq_left (le_of_not_ge h),zero_pow (by omega : d+2 ≠ 0)]
    have hwK : w ≤ K := by linarith [lt_of_not_ge h]
    have hposz : 0 ≤ -z := by linarith [lt_of_not_ge h]
    have hterm : w^(d+1)*(-z) ≤ K^(d+2) := by
      rw [show K^(d+2) = K^(d+1)*K from pow_succ K (d+1)]
      exact mul_le_mul (pow_le_pow_left₀ hw hwK _) (by linarith) hposz (pow_nonneg hK _)
    have hh : -(c*w^(d+1)*z) ≤ c*K^(d+2) := by
      rw [show -(c*w^(d+1)*z) = c*(w^(d+1)*(-z)) by ring]
      exact mul_le_mul_of_nonneg_left hterm hc
    linarith [pow_nonneg hw (d+2)]

private theorem lowerPowerAbsorbsIntoNextPowerWithArbitrarySlopeV1
    (d i : ℕ) (hi : i ≤ d) (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 0 ≤ w → w^i ≤ eps*w^(d+1)+C := by
  let R : ℝ := max 1 eps⁻¹
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  refine ⟨R^i,pow_nonneg hR0 _,?_⟩
  intro w hw
  by_cases h : w ≤ R
  · exact (pow_le_pow_left₀ hw h _).trans (le_add_of_nonneg_left (by positivity))
  · have hRw := le_of_not_ge h
    have hw1 : 1 ≤ w := hR.trans hRw
    have hEW : 1 ≤ eps*w := by
      rw [← mul_inv_cancel₀ heps.ne']
      exact mul_le_mul_of_nonneg_left ((le_max_right 1 eps⁻¹).trans hRw) heps.le
    have hv : w^i ≤ eps*w^(d+1) := by
      calc
        _ ≤ w^d := pow_le_pow_right₀ hw1 hi
        _ ≤ (eps*w)*w^d := le_mul_of_one_le_left (pow_nonneg hw _) hEW
        _ = _ := by rw [pow_succ]; ring
    exact hv.trans (le_add_of_nonneg_right (pow_nonneg hR0 _))


private theorem integrableLowerAbsolutePowerOfHigherV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsFiniteMeasure P]
    (X : Omega → ℝ) (hX : Measurable X) (n k : ℕ) (hk : k ≤ n)
    (hI : Integrable (fun w => |X w|^n) P) :
    Integrable (fun w => |X w|^k) P := by
  apply ((integrable_const (1:ℝ)).add hI).mono' (hX.abs.pow_const k).aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  by_cases h : |X w| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg _) h).trans
      (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) n))
  · exact (pow_le_pow_right₀ (le_of_not_ge h) hk).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem lindleySuccessorIntegrablePowerFromAbsolutePowersV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (W Z : Omega → ℝ) (hW : Measurable W) (hZ : Measurable Z)
    (n : ℕ) (hWi : Integrable (fun w => |W w|^n) P)
    (hZi : Integrable (fun w => |Z w|^n) P) :
    Integrable (fun w => (max 0 (W w+Z w))^n) P := by
  have h := (hWi.add hZi).const_mul ((2:ℝ)^n)
  apply h.mono' (((measurable_const.max (hW.add hZ)).pow_const n).aestronglyMeasurable)
  apply Eventually.of_forall
  intro w
  rw [Real.norm_of_nonneg (pow_nonneg (le_max_left _ _) _)]
  have hAdd : max 0 (W w+Z w) ≤ |W w|+|Z w| :=
    max_le (by positivity) (add_le_add (le_abs_self _) (le_abs_self _))
  by_cases hM : |W w| ≤ |Z w|
  · have hL : max 0 (W w+Z w) ≤ 2*|Z w| := hAdd.trans (by linarith)
    refine (pow_le_pow_left₀ (le_max_left _ _) hL _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) n)) (by positivity)
  · have hL : max 0 (W w+Z w) ≤ 2*|W w| := hAdd.trans (by linarith [le_of_not_ge hM])
    refine (pow_le_pow_left₀ (le_max_left _ _) hL _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) n)) (by positivity)


private theorem lindleyNegativeDriftGivesPolynomialExpectationStepV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → ℝ) (hZ : Measurable Z) (K : ℝ) (hK : 0 ≤ K) (hKZ : ∀ᵐ w ∂P, -K ≤ Z w)
    (d : ℕ) (hZi : Integrable (fun w => |Z w|^(d+2)) P)
    (hNeg : (∫ w, Z w ∂P) < 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
      ∀ (W : Omega → ℝ) (hW : Measurable W), (∀ᵐ w ∂P, 0 ≤ W w) →
        IndepFun W Z P → Integrable (fun w => |W w|^(d+2)) P →
        a*(∫ w, (W w)^(d+1) ∂P) ≤
          (∫ w, (W w)^(d+2) ∂P) -
          (∫ w, (max 0 (W w+Z w))^(d+2) ∂P) + C := by
  classical
  let k : ℕ := d+2
  let I := Finset.range (d+1)
  let u : ℝ := ∫ w, Z w ∂P
  let a : ℝ := - (k:ℝ)*u / 2
  have ha : 0 < a := by
    dsimp only [a]
    rw [show -(k:ℝ)*u = (k:ℝ)*(-u) by ring]
    have hk0 : 0 < (k:ℝ) := by dsimp [k]; positivity
    exact div_pos (mul_pos hk0 (neg_pos.mpr hNeg)) (by norm_num)
  let c (j : ℕ) : ℝ := ((k.choose j:ℕ):ℝ) * ∫ w, |Z w|^(k-j) ∂P
  have hc0 (j : ℕ) : 0 ≤ c j := mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))
  let S : ℝ := ∑ j ∈ I, c j
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => hc0 j)
  let eps : ℝ := a/(S+1)
  have hEps : 0 < eps := div_pos ha (by linarith)
  have hEpsS : eps*S ≤ a := by
    dsimp only [eps]
    calc
      _ = a * (S/(S+1)) := by ring
      _ ≤ a*1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith : 0 < S+1)).mpr (by linarith)) ha.le
      _ = _ := mul_one _
  have hC (j : ℕ) (hj : j ∈ I) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 0 ≤ w → w^j ≤ eps*w^(d+1)+C :=
    lowerPowerAbsorbsIntoNextPowerWithArbitrarySlopeV1 d j
      (by have h := Finset.mem_range.mp hj; omega) eps hEps
  let Cj (j : ℕ) : ℝ := if hj : j ∈ I then Classical.choose (hC j hj) else 0
  have hCj0 (j : ℕ) (hj : j ∈ I) : 0 ≤ Cj j := by
    simpa [Cj,hj] using (Classical.choose_spec (hC j hj)).1
  have hCjB (j : ℕ) (hj : j ∈ I) (w : ℝ) (hw : 0 ≤ w) :
      w^j ≤ eps*w^(d+1)+Cj j := by
    simpa [Cj,hj] using (Classical.choose_spec (hC j hj)).2 w hw
  let C : ℝ := (k:ℝ)*K^k + ∑ j ∈ I, c j*Cj j
  have hC0 : 0 ≤ C := add_nonneg (by positivity)
    (Finset.sum_nonneg fun j hj => mul_nonneg (hc0 j) (hCj0 j hj))
  refine ⟨a,C,ha,hC0,?_⟩
  intro W hW hW0 hInd hWi
  have hZLower (j : ℕ) (hj : j ≤ k) : Integrable (fun w => |Z w|^j) P :=
    integrableLowerAbsolutePowerOfHigherV1 P Z hZ k j hj hZi
  have hWLower (j : ℕ) (hj : j ≤ k) : Integrable (fun w => (W w)^j) P := by
    have hh := integrableLowerAbsolutePowerOfHigherV1 P W hW k j hj hWi
    exact hh.congr (hW0.mono (fun w hw => by
      change |W w|^j = (W w)^j
      rw [abs_of_nonneg hw]))
  have hZi1 : Integrable Z P := by
    have h := hZLower 1 (by dsimp [k]; omega)
    exact h.mono' hZ.aestronglyMeasurable (Eventually.of_forall fun w => by simp [Real.norm_eq_abs])
  have hWi1 : Integrable (fun w => (W w)^(d+1)) P := hWLower (d+1) (by dsimp [k]; omega)
  have hNext : Integrable (fun w => (max 0 (W w+Z w))^k) P :=
    lindleySuccessorIntegrablePowerFromAbsolutePowersV1 P W Z hW hZ k hWi hZi
  let L (w : Omega) := (k:ℝ)*(W w)^(d+1)*Z w
  let G (j : ℕ) (w : Omega) := ((k.choose j:ℕ):ℝ)*(W w)^j*|Z w|^(k-j)
  have hLi : Integrable L P := by
    have hind := hInd.comp (measurable_id.pow_const (d+1)) measurable_id
    have h := hind.integrable_mul hWi1 hZi1
    simpa [L,mul_assoc] using h.const_mul (k:ℝ)
  have hGi (j : ℕ) (hj : j ∈ I) : Integrable (G j) P := by
    have hjk : j ≤ k := by have h := Finset.mem_range.mp hj; dsimp [k]; omega
    have hiW := hWLower j hjk
    have hiZ := hZLower (k-j) (Nat.sub_le _ _)
    have hind := hInd.comp (measurable_id.pow_const j) (measurable_id.abs.pow_const (k-j))
    have h := hind.integrable_mul hiW hiZ
    simpa [G,mul_assoc] using h.const_mul ((k.choose j:ℕ):ℝ)
  have hPt : ∀ᵐ w ∂P, (max 0 (W w+Z w))^k ≤
      (W w)^k + L w + (k:ℝ)*K^k + ∑ j ∈ I, G j w := by
    filter_upwards [hW0,hKZ] with w hw hz
    exact lindleyPolynomialIncrementUpperFromNegativeBoundV1 (W w) (Z w) K hw hK hz d
  have hWk : Integrable (fun w => (W w)^k) P := hWLower k le_rfl
  have hCK : Integrable (fun _ : Omega => (k:ℝ)*K^k) P := integrable_const _
  have hSG : Integrable (fun w : Omega => ∑ j ∈ I, G j w) P :=
    integrable_finset_sum _ (fun j hj => hGi j hj)
  have hMon := integral_mono_ae hNext (((hWk.add hLi).add hCK).add hSG) hPt
  simp only [Pi.add_apply] at hMon
  have hIwl : Integrable (fun w => (W w)^k + L w) P := hWk.add hLi
  have hIleft : Integrable (fun w => (W w)^k + L w + (k:ℝ)*K^k) P := hIwl.add hCK
  have hEq1 : (∫ w, (W w)^k + L w + (k:ℝ)*K^k + ∑ j ∈ I, G j w ∂P) =
      (∫ w, (W w)^k + L w + (k:ℝ)*K^k ∂P) + (∫ w, ∑ j ∈ I, G j w ∂P) :=
    integral_add hIleft hSG
  have hEq2 : (∫ w, (W w)^k + L w + (k:ℝ)*K^k ∂P) =
      (∫ w, (W w)^k + L w ∂P) + (∫ _ : Omega, (k:ℝ)*K^k ∂P) :=
    integral_add hIwl hCK
  have hEq3 : (∫ w, (W w)^k + L w ∂P) = (∫ w, (W w)^k ∂P) + (∫ w, L w ∂P) :=
    integral_add hWk hLi
  rw [hEq1,hEq2,hEq3,integral_const,integral_finset_sum _ (fun j hj => hGi j hj)] at hMon
  have hLInt : (∫ w, L w ∂P) = (k:ℝ) * ((∫ w, (W w)^(d+1) ∂P) * u) := by
    have hind := hInd.comp (measurable_id.pow_const (d+1)) measurable_id
    have h := hind.integral_fun_mul_eq_mul_integral hWi1.aestronglyMeasurable hZi1.aestronglyMeasurable
    simpa only [L,mul_assoc,integral_const_mul,u,Function.comp_def,id_eq] using congrArg ((k:ℝ)*·) h
  have hGInt (j : ℕ) (hj : j ∈ I) :
      (∫ w, G j w ∂P) = c j * (∫ w, (W w)^j ∂P) := by
    have hjk : j ≤ k := by have h := Finset.mem_range.mp hj; dsimp [k]; omega
    have hind := hInd.comp (measurable_id.pow_const j) (measurable_id.abs.pow_const (k-j))
    have h := hind.integral_fun_mul_eq_mul_integral (hWLower j hjk).aestronglyMeasurable
        (hZLower (k-j) (Nat.sub_le _ _)).aestronglyMeasurable
    simp only [G,mul_assoc,integral_const_mul,c]
    rw [show (∫ w, (W w)^j * |Z w|^(k-j) ∂P) =
      (∫ w, (W w)^j ∂P)*(∫ w, |Z w|^(k-j) ∂P) from h]
    ring
  let V := ∫ w, (W w)^(d+1) ∂P
  have hV0 : 0 ≤ V := integral_nonneg_of_ae (hW0.mono (fun _ hw => pow_nonneg hw _))
  have hSum :
      (∑ j ∈ I, ∫ w, G j w ∂P) ≤ a*V + ∑ j ∈ I, c j*Cj j := by
    calc
      _ ≤ ∑ j ∈ I, c j*(eps*V+Cj j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [hGInt j hj]
        apply mul_le_mul_of_nonneg_left _ (hc0 j)
        have hjk : j ≤ k := by have h := Finset.mem_range.mp hj; dsimp [k]; omega
        have h := integral_mono_ae (hWLower j hjk) ((hWi1.const_mul eps).add (integrable_const (Cj j)))
          (hW0.mono (fun w hw => hCjB j hj (W w) hw))
        have heq : (∫ w, eps * (W w)^(d+1) + Cj j ∂P) =
            (∫ w, eps * (W w)^(d+1) ∂P) + (∫ _ : Omega, Cj j ∂P) :=
          integral_add (hWi1.const_mul eps) (integrable_const _)
        simp only [Pi.add_apply] at h
        rw [heq,integral_const_mul,integral_const] at h
        simpa only [V,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h
      _ = (eps*S)*V + ∑ j ∈ I, c j*Cj j := by
        simp only [mul_add,Finset.sum_add_distrib]
        congr 1
        rw [show eps*S*V = (eps*V)*∑ j ∈ I, c j by dsimp [S]; ring, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hEpsS hV0) le_rfl
  rw [hLInt] at hMon
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hMon
  change a*V ≤ _ - _ + C
  have hAU : (k:ℝ)*(V*u) = -(2*a*V) := by dsimp only [a]; ring
  linarith only [hMon,hSum,hAU]

private theorem deterministicFuturePathFunctionLawAndIndependenceOfCurrentCappedStepV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) (K eps : ℝ)
    (F : (NNReal → ℝ) → ℝ) (hF : Measurable F) :
    let W (w : Omega) := F (fun t => X t w)
    let W' (w : Omega) := F (fun t => X (1+t) w-X 1 w)
    let Y (w : Omega) := max (-K) (X 1 w)+eps
    P.map W' = P.map W ∧ IndepFun W' Y P := by
  let p (w : Omega) (t : NNReal) := X t w
  let s (w : Omega) (t : NNReal) := X (1+t) w-X 1 w
  let Y (w : Omega) := max (-K) (X 1 w)+eps
  have hp : Measurable p := measurable_pi_lambda _ hX.1
  have hs : Measurable s := measurable_pi_lambda _ (fun t => (hX.1 (1+t)).sub (hX.1 1))
  have hYm : Measurable Y := ((measurable_const.max (hX.1 1)).add measurable_const)
  have hRaw : Measurable[PerfCorrMSQ.natFiltr X 1] (X 1) :=
    measurable_iff_comap_le.mpr (le_iSup₂_of_le 1 le_rfl le_rfl)
  have hYr : Measurable[PerfCorrMSQ.natFiltr X 1] Y :=
    ((measurable_const.max hRaw).add measurable_const)
  have hPs : P.map s = P.map p := by
    simpa [s,p] using Bridges.chapterSixRawNaturalRestrictedShiftLawV2 P X hX 1 univ MeasurableSet.univ
  have hPW : P.map (F ∘ s) = P.map (F ∘ p) := by
    rw [← Measure.map_map hF hs,hPs,Measure.map_map hF hp]
  refine ⟨hPW,?_⟩
  change IndepFun (F ∘ s) Y P
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hU hV
  let A : Set Omega := Y ⁻¹' V
  let B : Set (NNReal → ℝ) := F ⁻¹' U
  have hA : MeasurableSet[PerfCorrMSQ.natFiltr X 1] A := hYr hV
  have hAm : MeasurableSet A := hYm hV
  have hB : MeasurableSet B := hF hU
  have hLaw : (P.restrict A).map s = P A • P.map p :=
    Bridges.chapterSixRawNaturalRestrictedShiftLawV2 P X hX 1 A hA
  have h := congrArg (fun μ : Measure (NNReal → ℝ) => μ B) hLaw
  rw [Measure.map_apply hs hB,Measure.restrict_apply (hs hB),Measure.smul_apply,smul_eq_mul,
    ← hPs,Measure.map_apply hs hB,mul_comm] at h
  exact h

private theorem boundedMonotoneCostFromTelescopingDriftV1
    (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : Monotone v)
    (c a : ℝ) (ha : 0 < a)
    (hDrift : ∀ i, a*v i ≤ u i-u (i+1)+c) :
    ∀ i, a*v i ≤ c := by
  intro i
  have hTel (m : ℕ) :
      a*(∑ j ∈ Finset.range m, v (i+j)) + u (i+m) ≤ c*(m:ℝ)+u i := by
    induction m with
    | zero => simp
    | succ m hrec =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      have hs := hDrift (i+m)
      rw [show i+(m+1) = i+m+1 by omega]
      linarith
  have hAll (m : ℕ) : (m:ℝ)*(a*v i-c) ≤ u i := by
    have hMv : (m:ℝ)*v i ≤ ∑ j ∈ Finset.range m, v (i+j) := by
      calc
        _ = ∑ _ ∈ Finset.range m, v i := by simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hv (Nat.le_add_right i j)
    have h := mul_le_mul_of_nonneg_left hMv ha.le
    linarith [hTel m,hu (i+m)]
  by_contra! hb
  have hd : 0 < a*v i-c := sub_pos.mpr hb
  obtain ⟨m,hm⟩ := exists_nat_gt (u i/(a*v i-c))
  exact (not_lt_of_ge (hAll m)) ((div_lt_iff₀ hd).mp hm)

private noncomputable def forwardLindleyMaximumV1 : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n+1, Y => max 0 (Y 0 + forwardLindleyMaximumV1 n (fun j => Y (j+1)))

private theorem forwardLindleyMaximumNonnegativeV1 (n : ℕ) (Y : ℕ → ℝ) :
    0 ≤ forwardLindleyMaximumV1 n Y := by
  cases n <;> simp [forwardLindleyMaximumV1]

private theorem forwardLindleyMaximumMonotoneV1 (Y : ℕ → ℝ) :
    Monotone (fun n => forwardLindleyMaximumV1 n Y) := by
  have h : ∀ (n : ℕ) (Y : ℕ → ℝ),
      forwardLindleyMaximumV1 n Y ≤ forwardLindleyMaximumV1 (n+1) Y := by
    intro n
    induction n with
    | zero => intro Y; simpa only [forwardLindleyMaximumV1] using forwardLindleyMaximumNonnegativeV1 1 Y
    | succ n ih =>
      intro Y
      simp only [forwardLindleyMaximumV1]
      exact max_le_max le_rfl (add_le_add_right (ih (fun j => Y (j+1))) _)
  exact monotone_nat_of_le_succ (fun n => h n Y)

private theorem forwardLindleyMaximumBoundsPartialSumV1 (Y : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    (∑ i ∈ Finset.range m, Y i) ≤ forwardLindleyMaximumV1 n Y := by
  revert Y m
  induction n with
  | zero =>
    intro Y m h
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    simp [hm,forwardLindleyMaximumV1]
  | succ n ih =>
    intro Y m h
    cases m with
    | zero => simpa using forwardLindleyMaximumNonnegativeV1 (n+1) Y
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [forwardLindleyMaximumV1]
      have hh := ih (fun j => Y (j+1)) m (Nat.le_of_succ_le_succ h)
      exact (by linarith : (∑ i ∈ Finset.range m, Y (i+1)) + Y 0 ≤
        Y 0 + forwardLindleyMaximumV1 n (fun i => Y (i+1))).trans (le_max_right _ _)

private theorem measurable_forwardLindleyMaximumV1 (n : ℕ) : Measurable (forwardLindleyMaximumV1 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [forwardLindleyMaximumV1]
    have hm : Measurable (fun Y : ℕ → ℝ => fun j => Y (j+1)) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (j+1)
    exact measurable_const.max ((measurable_pi_apply 0).add (ih.comp hm))

private noncomputable def adjustedCappedPathIncrementV1 (K epsilon : ℝ) (X : NNReal → ℝ) (j : ℕ) : ℝ :=
  max (-K) (X ((j+1:ℕ):NNReal) - X (j:NNReal)) + epsilon

private theorem measurable_adjustedCappedPathIncrementsV1 (K epsilon : ℝ) :
    Measurable (adjustedCappedPathIncrementV1 K epsilon) := by
  apply measurable_pi_lambda
  intro j
  have hA : Measurable (fun γ : NNReal → ℝ => γ (((j+1):ℕ):NNReal)) := measurable_pi_apply _
  have hB : Measurable (fun γ : NNReal → ℝ => γ (j:NNReal)) := measurable_pi_apply _
  exact ((measurable_const.max (hA.sub hB)).add measurable_const)

private theorem adjustedCappedPathIncrementAfterShiftV1 (K eps : ℝ) (X : NNReal → ℝ) (j : ℕ) :
    adjustedCappedPathIncrementV1 K eps (fun t => X (1+t)-X 1) j =
      adjustedCappedPathIncrementV1 K eps X (j+1) := by
  unfold adjustedCappedPathIncrementV1
  push_cast
  rw [show 1+((j:NNReal)+1) = (j:NNReal)+1+1 by ring,
    show 1+(j:NNReal) = (j:NNReal)+1 by ring]
  congr 2
  ring

private theorem cappedAdjustedSkeletonPrefixMomentsUniformV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 ≤ eps)
    (d : ℕ)
    (hZ : Integrable (fun w => |max (-K) (X 1 w) + eps|^(d+2)) P)
    (hNeg : (∫ w, max (-K) (X 1 w) + eps ∂P) < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun w => (forwardLindleyMaximumV1 n
        (adjustedCappedPathIncrementV1 K eps (fun t => X t w)))^(d+1)) P ∧
      (∫ w, (forwardLindleyMaximumV1 n (adjustedCappedPathIncrementV1 K eps (fun t => X t w)))^(d+1) ∂P)
        ≤ C := by
  let V (w : Omega) (t : NNReal) := X t w
  let V' (w : Omega) (t : NNReal) := X (1+t) w-X 1 w
  let F (n : ℕ) (x : NNReal → ℝ) := forwardLindleyMaximumV1 n (adjustedCappedPathIncrementV1 K eps x)
  let W (n : ℕ) (w : Omega) := F n (V w)
  let W' (n : ℕ) (w : Omega) := F n (V' w)
  let Z (w : Omega) := max (-K) (X 1 w)+eps
  let k : ℕ := d+2
  have hV : Measurable V := measurable_pi_lambda _ hX.1
  have hV' : Measurable V' := measurable_pi_lambda _ fun t => (hX.1 _).sub (hX.1 _)
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_forwardLindleyMaximumV1 n).comp (measurable_adjustedCappedPathIncrementsV1 K eps)
  have hW (n : ℕ) : Measurable (W n) := (hF n).comp hV
  have hW' (n : ℕ) : Measurable (W' n) := (hF n).comp hV'
  have hZm : Measurable Z := ((measurable_const.max (hX.1 1)).add measurable_const)
  have hKZ : ∀ᵐ w ∂P, -K ≤ Z w :=
    Eventually.of_forall fun w => (le_max_left (-K) (X 1 w)).trans (le_add_of_nonneg_right heps)
  have hW0 (n : ℕ) (w : Omega) : 0 ≤ W n w := forwardLindleyMaximumNonnegativeV1 n _
  have hW'0 (n : ℕ) (w : Omega) : 0 ≤ W' n w := forwardLindleyMaximumNonnegativeV1 n _
  have hi (n : ℕ) : IdentDistrib (W' n) (W n) P P ∧ IndepFun (W' n) Z P := by
    obtain ⟨hl,hi⟩ := deterministicFuturePathFunctionLawAndIndependenceOfCurrentCappedStepV1
      P X hX K eps (F n) (hF n)
    exact ⟨⟨(hW' n).aemeasurable,(hW n).aemeasurable,hl⟩,hi⟩
  have hRec (n : ℕ) : W (n+1) =ᵐ[P] (fun w => max 0 (W' n w + Z w)) := by
    filter_upwards [hX.2.1] with w hw
    change forwardLindleyMaximumV1 (n+1) (adjustedCappedPathIncrementV1 K eps (V w)) = _
    simp only [forwardLindleyMaximumV1]
    have h0 : adjustedCappedPathIncrementV1 K eps (V w) 0 = Z w := by
      simp [adjustedCappedPathIncrementV1,V,Z,hw]
    have h1 : (fun j : ℕ => adjustedCappedPathIncrementV1 K eps (V w) (j+1)) =
        adjustedCappedPathIncrementV1 K eps (V' w) := by
      funext j
      exact (adjustedCappedPathIncrementAfterShiftV1 K eps (V w) j).symm
    rw [h0,h1]
    exact congrArg (max 0) (add_comm _ _)
  have hInt (n : ℕ) : Integrable (fun w => |W n w|^k) P := by
    induction n with
    | zero => dsimp [W,F,forwardLindleyMaximumV1,k]; simp
    | succ n h =>
      have hd := (hi n).1.comp ((measurable_id.abs).pow_const k)
      have hi' : Integrable (fun w => |W' n w|^k) P := hd.integrable_iff.mpr h
      have hn := lindleySuccessorIntegrablePowerFromAbsolutePowersV1 P (W' n) Z (hW' n) hZm k hi' hZ
      apply hn.congr
      filter_upwards [hRec n] with w hw
      change (max 0 (W' n w + Z w))^k = |W (n+1) w|^k
      rw [abs_of_nonneg (hW0 (n+1) w),hw]
  have hLow (n : ℕ) (j : ℕ) (hj : j ≤ k) : Integrable (fun w => (W n w)^j) P := by
    have h := integrableLowerAbsolutePowerOfHigherV1 P (W n) (hW n) k j hj (hInt n)
    simpa only [abs_of_nonneg (hW0 _ _)] using h
  obtain ⟨a,C,ha,hC,hD⟩ := lindleyNegativeDriftGivesPolynomialExpectationStepV1
    P Z hZm K hK hKZ d hZ hNeg
  let M (n : ℕ) : ℝ := ∫ w, (W n w)^k ∂P
  let Vn (n : ℕ) : ℝ := ∫ w, (W n w)^(d+1) ∂P
  have hM0 (n : ℕ) : 0 ≤ M n := integral_nonneg fun w => pow_nonneg (hW0 n w) _
  have hVm : Monotone Vn := by
    intro i j hij
    apply integral_mono (hLow i (d+1) (by dsimp [k]; omega)) (hLow j (d+1) (by dsimp [k]; omega))
    intro w
    exact pow_le_pow_left₀ (hW0 i w) (forwardLindleyMaximumMonotoneV1 _ hij) _
  have hStep (n : ℕ) : a*Vn n ≤ M n - M (n+1) + C := by
    have hd := (hi n).1.comp ((measurable_id.abs).pow_const k)
    have hi' : Integrable (fun w => |W' n w|^k) P := hd.integrable_iff.mpr (hInt n)
    have hh := hD (W' n) (hW' n) (Eventually.of_forall (hW'0 n)) (hi n).2 hi'
    have hlo := ((hi n).1.comp (measurable_id.pow_const (d+1))).integral_eq
    have hup := ((hi n).1.comp (measurable_id.pow_const k)).integral_eq
    change (∫ w, (W' n w)^(d+1) ∂P) = Vn n at hlo
    change (∫ w, (W' n w)^k ∂P) = M n at hup
    change a*(∫ w, (W' n w)^(d+1) ∂P) ≤
      (∫ w, (W' n w)^k ∂P) - (∫ w, (max 0 (W' n w+Z w))^k ∂P) + C at hh
    have heq : (∫ w, (max 0 (W' n w+Z w))^k ∂P) = M (n+1) :=
      integral_congr_ae ((hRec n).symm.mono (fun w hw => by
        change (max 0 (W' n w+Z w))^k = (W (n+1) w)^k
        exact congrArg (fun x : ℝ => x^k) hw))
    rw [hlo,hup,heq] at hh
    exact hh
  refine ⟨C/a,div_nonneg hC ha.le,fun n => ⟨hLow n (d+1) (by dsimp [k]; omega),?_⟩⟩
  exact (le_div_iff₀ ha).mpr (by
    rw [mul_comm]
    exact boundedMonotoneCostFromTelescopingDriftV1 M Vn hM0 hVm C a ha hStep n)


private theorem levyBoundedUltimateSupremumHasMeasurableVersionV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hBounded : ∀ᵐ w ∂P, ∃ M : ℝ, ∀ t : NNReal, X t w ≤ M) :
    AEMeasurable (fun w => sSup {y : ℝ | ∃ t : NNReal, y = X t w}) P := by
  obtain ⟨M,hMm,hM0,hUp,hLo⟩ := measurableRawPathSupremumFunctionalV1
  let Y (w : Omega) := M (fun t => X t w)
  have hY : Measurable Y := hMm.comp (measurable_pi_lambda _ hX.1)
  apply hY.aemeasurable.congr
  filter_upwards [hBounded,hX.2.1,hX.2.2.2.2] with w hb h0 hc
  obtain ⟨b,hb⟩ := hb
  let S := {y : ℝ | ∃ t : NNReal, y = X t w}
  have hS : BddAbove S := ⟨b,by rintro _ ⟨t,rfl⟩; exact hb t⟩
  have hNon : S.Nonempty := ⟨0,⟨0,h0.symm⟩⟩
  have hSup0 : 0 ≤ sSup S := le_csSup hS ⟨0,h0.symm⟩
  have hSupLe (t : NNReal) : X t w ≤ sSup S := le_csSup hS ⟨t,rfl⟩
  change M (fun t => X t w) = sSup S
  apply le_antisymm (hUp _ _ hSup0 hSupLe)
  exact csSup_le hNon (by rintro _ ⟨t,rfl⟩; exact hLo _ (fun r => (hc r).1) ⟨_,hSup0,hSupLe⟩ t)

private theorem boundedNontrivialLevyPathsHaveStrictNegativeExtendedMeanV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hNon : Kyprianou.Ch07.IsNontrivialLevyProcess P X)
    (hFin : Kyprianou.Ch07.positiveMeanPart P X < ⊤)
    (hBounded : ∀ᵐ w ∂P, ∃ M : ℝ, ∀ t : NNReal, X t w ≤ M) :
    Kyprianou.Ch07.positiveMeanPart P X < Kyprianou.Ch07.negativeMeanPart P X := by
  rcases lt_trichotomy (Kyprianou.Ch07.positiveMeanPart P X) (Kyprianou.Ch07.negativeMeanPart P X) with
    h|h|h
  · exact h
  · have hOsc := Kyprianou.Ch07.Bridges.finiteZeroMeanLevyOscillates P X hX h hFin hNon
    have hFalse : ∀ᵐ w ∂P, False := by
      filter_upwards [hBounded,hOsc] with w hb ho
      obtain ⟨b,hb⟩ := hb
      obtain ⟨t,ht,hG⟩ := ho.1 (b+1) 0
      linarith [hb t]
    have hZero : P = 0 := by simpa using hFalse
    exact False.elim (by simpa using congrArg (fun (m : Measure Omega) => m univ) hZero)
  · have hDrift := (Kyprianou.Ch07.Bridges.strictExtendedMeanDrift P X hX).1 h
    have hFalse : ∀ᵐ w ∂P, False := by
      filter_upwards [hBounded,hDrift] with w hb hd
      obtain ⟨b,hb⟩ := hb
      obtain ⟨t,ht⟩ := eventually_atTop.mp (tendsto_atTop.mp hd (b+1))
      linarith [ht t le_rfl,hb t]
    have hZero : P = 0 := by simpa using hFalse
    exact False.elim (by simpa using congrArg (fun (m : Measure Omega) => m univ) hZero)

private theorem trivialLevyPathsAreIdenticallyZeroAEV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hTriv : ¬ Kyprianou.Ch07.IsNontrivialLevyProcess P X) :
    ∀ᵐ w ∂P, ∀ t : NNReal, X t w = 0 := by
  let T (q : ℚ) := Real.toNNReal (q:ℝ)
  have hSingle (q : ℚ) : ∀ᵐ w ∂P, X (T q) w = 0 := by
    have hz : P {w | X (T q) w ≠ 0} = 0 := by
      by_contra h
      exact hTriv ⟨T q,h⟩
    exact (measure_eq_zero_iff_ae_notMem.mp hz).mono (fun w hw => by
      simpa only [mem_setOf_eq,not_ne_iff] using hw)
  have hAll := ae_all_iff.mpr hSingle
  filter_upwards [hAll,hX.2.2.2.2] with w hw hc
  intro t
  by_contra h
  have he : ∀ᶠ u in nhdsWithin t (Ici t), X u w ≠ 0 :=
    (hc t).1.tendsto.eventually (isOpen_ne.mem_nhds h)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨q,hqt,hqe⟩ := exists_rat_btwn (show (t:ℝ) < (t:ℝ)+δ by linarith)
  have hq0 : 0 ≤ (q:ℝ) := (NNReal.coe_nonneg t).trans hqt.le
  have hu : (T q:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hq0
  have hut : t ≤ T q := by exact_mod_cast (show (t:ℝ) ≤ (T q:ℝ) by rw [hu]; exact hqt.le)
  have hd : T q ∈ Metric.ball t δ := by
    change dist (T q) t < δ
    rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
    linarith
  exact (hδ' ⟨hd,hut⟩) (hw q)

private theorem adjustedCappedSkeletonPrefixDominatesLinearActualSkeletonV1
    (X : NNReal → ℝ) (h0 : X 0 = 0) (K eps : ℝ) (n : ℕ) :
    X (n:NNReal) + eps*n ≤
      forwardLindleyMaximumV1 n (adjustedCappedPathIncrementV1 K eps X) := by
  apply LE.le.trans _ (forwardLindleyMaximumBoundsPartialSumV1 _ n n le_rfl)
  have hTel : ∀ j : ℕ, (∑ i ∈ Finset.range j,
      (X (((i+1):ℕ):NNReal)-X (i:NNReal)+eps)) = X (j:NNReal)+eps*j := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ j ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  rw [← hTel n]
  apply Finset.sum_le_sum
  intro i _
  unfold adjustedCappedPathIncrementV1
  exact add_le_add (le_max_right _ _) le_rfl


private theorem measurablePowerEnvelopeFromFiniteLowerIntegralV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (G : Omega → ℝ≥0∞) (hG : Measurable G) (hGi : (∫⁻ w, G w ∂P) < ⊤)
    (p : ℕ) (hp : 0 < p) :
    ∃ M : Omega → ℝ, Measurable M ∧ (∀ w, 0 ≤ M w) ∧ Integrable (fun w => (M w)^p) P ∧
      ∀ᵐ w ∂P, ∀ x : ℝ, ENNReal.ofReal (x^p) ≤ G w → 0 ≤ x → x ≤ M w := by
  let M (w : Omega) := (G w).toReal ^ (1 / (p:ℝ))
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
  have hM : Measurable M := by
    unfold M
    have hr : Continuous (fun x : ℝ => x ^ (1 / (p:ℝ))) := by
      apply Real.continuous_rpow_const
      positivity
    exact hr.measurable.comp (ENNReal.measurable_toReal.comp hG)
  have hM0 (w : Omega) : 0 ≤ M w := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hMp (w : Omega) : M w ^ p = (G w).toReal := by
    change ((G w).toReal ^ (1 / (p:ℝ))) ^ p = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
      div_mul_cancel₀ _ hpr.ne',Real.rpow_one]
  have hfin := ae_lt_top' hG.aemeasurable hGi.ne
  refine ⟨M,hM,hM0,⟨(hM.pow_const _).aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_enorm]
    convert hGi using 1
    apply lintegral_congr_ae
    filter_upwards [hfin] with w hw
    change ‖M w ^ p‖ₑ = G w
    rw [hMp,Real.enorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hw.ne]
  · filter_upwards [hfin] with w hw
    intro x hx hx0
    have hP := ENNReal.toReal_mono hw.ne hx
    rw [ENNReal.toReal_ofReal (pow_nonneg hx0 _),← hMp] at hP
    exact (pow_le_pow_iff_left₀ hx0 (hM0 w) hp.ne').mp hP

private theorem uniformlyBoundedIncreasingPowerMeansGiveMeasurableEnvelopeV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (F : ℕ → Omega → ℝ) (hF : ∀ n, Measurable (F n))
    (hF0 : ∀ n w, 0 ≤ F n w) (hFm : ∀ w, Monotone (fun n => F n w))
    (p : ℕ) (hp : 0 < p) (C : ℝ)
    (hI : ∀ n, Integrable (fun w => (F n w)^p) P)
    (hC : ∀ n, (∫ w, (F n w)^p ∂P) ≤ C) :
    ∃ M : Omega → ℝ, Measurable M ∧ (∀ w, 0 ≤ M w) ∧ Integrable (fun w => (M w)^p) P ∧
      ∀ᵐ w ∂P, ∀ n, F n w ≤ M w := by
  let g (n : ℕ) (w : Omega) := ENNReal.ofReal ((F n w)^p)
  let G (w : Omega) := ⨆ n, g n w
  have hg (n : ℕ) : Measurable (g n) := ((hF n).pow_const _).ennreal_ofReal
  have hgm : Monotone g := fun i j hij w =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hF0 i w) (hFm w hij) _)
  have hGi : (∫⁻ w, G w ∂P) < ⊤ := by
    have hCfin : ENNReal.ofReal C < ⊤ := ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt ?_ hCfin
    change (∫⁻ w, ⨆ n, g n w ∂P) ≤ ENNReal.ofReal C
    rw [lintegral_iSup hg hgm]
    apply iSup_le
    intro n
    change (∫⁻ w, ENNReal.ofReal ((F n w)^p) ∂P) ≤ ENNReal.ofReal C
    rw [← ofReal_integral_eq_lintegral_ofReal (hI n)
      (Eventually.of_forall (fun w => pow_nonneg (hF0 n w) _))]
    exact ENNReal.ofReal_le_ofReal (hC n)
  obtain ⟨M,hm,h0,hi,hAll⟩ := measurablePowerEnvelopeFromFiniteLowerIntegralV1
    P G (Measurable.iSup hg) hGi p hp
  exact ⟨M,hm,h0,hi,hAll.mono fun w hw n => hw (F n w) (le_iSup (fun n => g n w) n) (hF0 n w)⟩

private theorem penaltyPowerSeriesBoundByOneHigherMomentV1
    (p : ℕ) (hp : 0 < p) (eps y : ℝ) (heps : 0 < eps) (hy : 0 ≤ y) :
    (∑' n : ℕ, ENNReal.ofReal ((max 0 (y-eps*n))^p)) ≤
      ENNReal.ofReal ((y/eps+1)*y^p) := by
  let N := Nat.ceil (y/eps)
  have hNy : y/eps ≤ (N:ℝ) := Nat.le_ceil _
  have hNup : (N:ℝ) ≤ y/eps+1 := (Nat.ceil_lt_add_one (div_nonneg hy heps.le)).le
  have hz (n : ℕ) (hn : n ∉ Finset.range N) : ENNReal.ofReal ((max 0 (y-eps*n))^p) = 0 := by
    have hn' : N ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    have hnR : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn'
    have he := (div_le_iff₀ heps).mp (hNy.trans hnR)
    have hneg : y-eps*n ≤ 0 := by linarith
    rw [max_eq_left hneg,zero_pow hp.ne',ENNReal.ofReal_zero]
  rw [tsum_eq_sum hz]
  calc
    _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (y^p) := by
      apply Finset.sum_le_sum
      intro n _
      have hh : 0 ≤ eps*(n:ℝ) := by positivity
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_left _ _)
        (max_le hy (by linarith)) p)
    _ = ENNReal.ofReal ((N:ℝ)*y^p) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hNup (pow_nonneg hy _))

private theorem linearlyPenalizedIdenticallyDistributedEnvelopeHasOneLessMomentV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (B : ℕ → Omega → ℝ) (hB : ∀ n, Measurable (B n)) (hB0 : ∀ n w, 0 ≤ B n w)
    (hId : ∀ n, IdentDistrib (B n) (B 0) P P) (p : ℕ) (hp : 0 < p) (eps : ℝ) (heps : 0 < eps)
    (hLow : Integrable (fun w => (B 0 w)^p) P) (hHigh : Integrable (fun w => (B 0 w)^(p+1)) P) :
    ∃ M : Omega → ℝ, Measurable M ∧ (∀ w, 0 ≤ M w) ∧ Integrable (fun w => (M w)^p) P ∧
      ∀ᵐ w ∂P, ∀ n, B n w - eps*n ≤ M w := by
  let F (n : ℕ) (x : ℝ) := ENNReal.ofReal ((max 0 (x-eps*n))^p)
  let G (w : Omega) := ∑' n : ℕ, F n (B n w)
  have hF (n : ℕ) : Measurable (F n) := by unfold F; fun_prop
  have hG : Measurable G := Measurable.ennreal_tsum fun n => (hF n).comp (hB n)
  have hBi : Integrable (fun w => ((B 0 w)/eps+1)*(B 0 w)^p) P := by
    have hEq (w : Omega) :
        ((B 0 w)/eps+1)*(B 0 w)^p = eps⁻¹*(B 0 w)^(p+1)+(B 0 w)^p := by
      rw [pow_succ,div_eq_mul_inv]
      ring
    exact ((hHigh.const_mul eps⁻¹).add hLow).congr
      (Eventually.of_forall fun w => (hEq w).symm)
  have hGfin : (∫⁻ w, G w ∂P) < ⊤ := by
    unfold G
    have hFB (n : ℕ) : AEMeasurable (fun w => F n (B n w)) P :=
      ((hF n).comp (hB n)).aemeasurable
    rw [lintegral_tsum hFB]
    have hEq (n : ℕ) : (∫⁻ w, F n (B n w) ∂P) = (∫⁻ w, F n (B 0 w) ∂P) :=
      ((hId n).comp (hF n)).lintegral_eq
    simp_rw [hEq]
    have hFB0 (n : ℕ) : AEMeasurable (fun w => F n (B 0 w)) P :=
      ((hF n).comp (hB 0)).aemeasurable
    rw [← lintegral_tsum hFB0]
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (((B 0 w)/eps+1)*(B 0 w)^p) ∂P :=
        lintegral_mono fun w => penaltyPowerSeriesBoundByOneHigherMomentV1 p hp eps (B 0 w) heps (hB0 0 w)
      _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hBi (Eventually.of_forall fun w => by
          have hb := hB0 0 w
          positivity)]
        exact ENNReal.ofReal_lt_top
  obtain ⟨M,hm,h0,hi,hD⟩ := measurablePowerEnvelopeFromFiniteLowerIntegralV1 P G hG hGfin p hp
  refine ⟨M,hm,h0,hi,hD.mono (fun w hw n => ?_)⟩
  apply (le_max_right 0 (B n w-eps*n)).trans
  exact hw _ (ENNReal.le_tsum n) (le_max_left _ _)


private noncomputable def pathUpperMaximumSamplesV1 (t : NNReal) : ℕ → NNReal
  | 0 => 0
  | 1 => t
  | j+2 => TopologicalSpace.denseSeq NNReal j

private noncomputable def measurablePathUpperMaximumV1 (t : NNReal) (f : NNReal → ℝ) : ℝ :=
  (⨆ i : ℕ, if pathUpperMaximumSamplesV1 t i ≤ t
    then ENNReal.ofReal (f (pathUpperMaximumSamplesV1 t i)) else 0).toReal

private theorem measurable_measurablePathUpperMaximumV1 (t : NNReal) :
    Measurable (measurablePathUpperMaximumV1 t) := by
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iSup
  intro i
  by_cases hi : pathUpperMaximumSamplesV1 t i ≤ t
  · simpa only [hi,if_true] using
      (measurable_pi_apply (pathUpperMaximumSamplesV1 t i)).ennreal_ofReal
  · simp only [hi,if_false]
    exact measurable_const

private theorem measurablePathUpperMaximumEqualsGenuineV1
    (f : NNReal → ℝ) (h0 : f 0 = 0)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (t : NNReal) (hb : BddAbove (range (fun s : Icc (0:NNReal) t => f s.1))) :
    measurablePathUpperMaximumV1 t f = sSup (f '' Icc (0:NNReal) t) := by
  let S := pathUpperMaximumSamplesV1 t
  have hd : Dense (range S) := by
    apply (TopologicalSpace.denseRange_denseSeq NNReal).mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i+2,rfl⟩
  have h0' : (0:NNReal) ∈ range S := ⟨0,rfl⟩
  have ht' : t ∈ range S := ⟨1,rfl⟩
  have he : f '' Icc (0:NNReal) t = range (fun u : Icc (0:NNReal) t => f u.1) := by ext; simp
  rw [he,← iSup]
  exact AvramDividend.Classical.avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
    f hr h0 S hd h0' t ht' hb

private theorem cadlagPathIncrementBlockBoundByMeasurableMaximumV1
    (f : NNReal → ℝ)
    (hr : ∀ u, ContinuousWithinAt f (Ici u) u)
    (hl : ∀ u, u = 0 ∨ ∃ v, Tendsto f (nhdsWithin u (Iio u)) (𝓝 v))
    (i u : NNReal) (hu : u ≤ 1) :
    f (i+u)-f i ≤ measurablePathUpperMaximumV1 1 (fun r => f (i+r)-f i) := by
  let g (r : NNReal) := f (i+r)-f i
  have hg0 : g 0 = 0 := by simp [g]
  have hgr (r : NNReal) : ContinuousWithinAt g (Ici r) r := by
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    exact (hr (i+r)).comp (continuousAt_const.add continuousAt_id).continuousWithinAt
      (fun _ h => add_le_add_right h i)
  obtain ⟨C,hC⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr (fun t => by
    rcases hl t with h|h
    · subst t; exact ⟨f 0,by simp⟩
    · exact h) (i+1)
  have hb : BddAbove (range (fun t : Icc (0:NNReal) 1 => g t.1)) := by
    refine ⟨C-f i,?_⟩
    rintro _ ⟨a,rfl⟩
    apply sub_le_sub_right
    exact hC ⟨⟨i+a.1,⟨zero_le,add_le_add_right a.2.2 i⟩⟩,rfl⟩
  rw [measurablePathUpperMaximumEqualsGenuineV1 g hg0 hgr 1 hb]
  obtain ⟨D,hD⟩ := hb
  apply le_csSup
  · refine ⟨D,?_⟩
    rintro x ⟨t,ht,rfl⟩
    exact hD ⟨⟨t,ht⟩,rfl⟩
  · exact ⟨u,⟨zero_le,hu⟩,rfl⟩




private theorem powerIntegrableOfAffineHalfTailBoundV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (M Z : Omega → ℝ) (hM : AEMeasurable M P) (hZ : AEMeasurable Z P)
    (hM0 : 0 ≤ᵐ[P] M) (hZ0 : 0 ≤ᵐ[P] Z)
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 0 < n)
    (hi : Integrable (fun w => Z w ^ n) P)
    (hTail : ∀ a : ℝ, K ≤ a → P {w | 2*a < M w} * (1/2 : ENNReal) ≤ P {w | a < Z w}) :
    Integrable (fun w => M w ^ n) P := by
  let Y (w : Omega) := M w ^ n
  let V (w : Omega) := (2*(K+Z w))^n
  have hYM : AEMeasurable Y P := hM.pow_const n
  have hVM : AEMeasurable V P := ((aemeasurable_const.add hZ).const_mul _).pow_const n
  have hi' : Integrable V P := by
    have h := ((integrable_const (K^n)).add hi).const_mul ((4:ℝ)^n)
    apply h.mono' hVM.aestronglyMeasurable
    filter_upwards [hZ0] with w hw
    change 0 ≤ Z w at hw
    have hV0 : 0 ≤ V w := by dsimp [V]; positivity
    rw [Real.norm_of_nonneg hV0]
    have hn0 : 0 ≤ max K (Z w) := hK.trans (le_max_left _ _)
    have hbound : 2*(K+Z w) ≤ 4*max K (Z w) := by linarith [le_max_left K (Z w),le_max_right K (Z w)]
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(K+Z w)) hbound n).trans ?_
    rw [mul_pow]
    gcongr
    by_cases h : Z w ≤ K
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hw _)
    · rw [max_eq_right (le_of_not_ge h)]
      exact le_add_of_nonneg_left (pow_nonneg hK _)
  apply Kyprianou.Ch07.Bridges.integrableOfHalfTailBound P Y V hYM
    (hM0.mono fun _ hw => pow_nonneg hw _) (hZ0.mono fun w hw => by change 0 ≤ Z w at hw; dsimp [V]; positivity) hi'
  intro t ht
  let r : ℝ := t ^ (1/(n:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : r^n = t := by
    dsimp [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,one_div_mul_cancel hnr,Real.rpow_one]
  have hYeq : P {w | t < Y w} = P {w | r < M w} := by
    apply measure_congr
    filter_upwards [hM0] with w hw
    apply propext
    change t < M w^n ↔ r < M w
    rw [← hpow]
    exact pow_lt_pow_iff_left₀ hr.le hw hn.ne'
  have hVeq : P {w | t < V w} = P {w | r < 2*(K+Z w)} := by
    apply measure_congr
    filter_upwards [hZ0] with w hw
    change 0 ≤ Z w at hw
    apply propext
    change t < (2*(K+Z w))^n ↔ r < 2*(K+Z w)
    rw [← hpow]
    exact pow_lt_pow_iff_left₀ hr.le (by positivity) hn.ne'
  rw [hYeq,hVeq]
  by_cases ha : K ≤ r/2
  · have h := hTail (r/2) ha
    rw [show 2*(r/2) = r by ring] at h
    exact h.trans (measure_mono (fun w hw => by
      change r/2 < Z w at hw
      change r < 2*(K+Z w)
      linarith))
  · have hfull : P {w | r < 2*(K+Z w)} = 1 := by
      rw [← measure_univ (μ := P)]
      apply measure_congr
      filter_upwards [hZ0] with w hw
      change 0 ≤ Z w at hw
      have he : r < 2*(K+Z w) := by linarith [lt_of_not_ge ha]
      exact propext (show (r < 2*(K+Z w)) ↔ True from iff_true_intro he)
    rw [hfull]
    calc
      _ ≤ P {w | r < M w} * 1 := by gcongr; norm_num
      _ ≤ 1 := by simpa only [mul_one] using (show P {w | r < M w} ≤ 1 from by rw [← measure_univ (μ := P)]; exact measure_mono (subset_univ _))

private theorem realLevyUnitSupremumPositivePowerMomentV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (n : ℕ) (hn : 0 < n) (hInt : Integrable (fun w => (max 0 (X 1 w))^n) P) :
    Integrable (fun w => (runningMaximum X 1 w)^n) P := by
  let M := runningMaximum X 1
  let Z (w : Omega) := max 0 (X 1 w)
  have hM : AEMeasurable M P := by
    exact Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
      (fun _ => 1) aemeasurable_const
  have hZ : AEMeasurable Z P := (measurable_const.max (hX.1 1)).aemeasurable
  obtain ⟨K,hK,hGood⟩ := Kyprianou.Ch07.Bridges.unitResidualUniformHalf P X hX
  let samples : ℕ → NNReal
    | 0 => 0
    | 1 => 1
    | i+2 => TopologicalSpace.denseSeq NNReal i
  have hd : Dense (range samples) := by
    apply (TopologicalSpace.denseRange_denseSeq NNReal).mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i+2,rfl⟩
  have h0 : (0 : NNReal) ∈ range samples := ⟨0,rfl⟩
  have h1 : (1 : NNReal) ∈ range samples := ⟨1,rfl⟩
  have hBounds : ∀ᵐ w ∂P, BddAbove (range (fun t : Icc (0:NNReal) 1 => X t.1 w)) := by
    filter_upwards [hX.2.2.2.2] with w hw
    exact AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hw u).1) (fun u => by
        rcases (hw u).2 with h | h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) 1
  have hSet (w : Omega) : (fun u => X u w) '' Icc (0:NNReal) 1 =
      range (fun t : Icc (0:NNReal) 1 => X t.1 w) := by ext y; simp
  have hM0 : 0 ≤ᵐ[P] M := by
    filter_upwards [hX.2.1,hBounds] with w hw hb
    change 0 ≤ sSup ((fun u => X u w) '' Icc (0:NNReal) 1)
    rw [hSet w,← hw]
    exact le_csSup hb ⟨⟨0,⟨le_rfl,zero_le⟩⟩,rfl⟩
  apply powerIntegrableOfAffineHalfTailBoundV1 P M Z hM hZ hM0
    (Eventually.of_forall fun _ => le_max_left _ _) K hK n hn hInt
  intro a ha
  let g (x : ℝ) := max 0 x
  have hg : Measurable g := measurable_const.max measurable_id
  have hl (x y : ℝ) : g x ≤ g y + |y-x| := by
    change max 0 x ≤ max 0 y + |y-x|
    apply max_le (by positivity)
    linarith [le_max_right (0:ℝ) y,neg_abs_le (y-x)]
  have hh := Kyprianou.Ch07.Bridges.countableGridLipschitzMaximalTail P X hX g hg hl samples a (hGood a ha)
  have hmeasure :
      P {w | 2*a < M w} ≤ P {w | ∃ i : ℕ, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)} := by
    apply measure_mono_ae
    filter_upwards [hX.2.1,hX.2.2.2.2,hBounds] with w hz hr hb
    intro hlt
    change 2*a < M w at hlt
    change ∃ i : ℕ, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)
    by_contra! h
    have hs : (⨆ i : ℕ, if samples i ≤ 1 then ENNReal.ofReal (X (samples i) w) else 0)
        ≤ ENNReal.ofReal (2*a) := by
      apply iSup_le
      intro i
      split_ifs with hi
      · exact ENNReal.ofReal_le_ofReal ((le_max_right (0:ℝ) _).trans (h i hi))
      · exact bot_le
    have hrep := AvramDividend.Classical.avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
      (fun u => X u w) (fun u => (hr u).1) hz samples hd h0 1 h1 hb
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*a),hrep] at h'
    have hlt' : 2*a < ⨆ t : Icc (0:NNReal) 1, X t.1 w := by
      simpa only [M,runningMaximum,hSet,iSup] using hlt
    exact (not_lt_of_ge h') hlt'
  exact (show P {w | 2*a < M w} * (1/2 : ENNReal) ≤ _ from by gcongr).trans hh


private theorem realLevyPositiveMarginalPowerMomentFromLargePositiveJumpsV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (n : ℕ) (hBig : (∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ n) ∂Pi) < ⊤)
    (t : NNReal) (ht : 0 < t) :
    Integrable (fun w => (max 0 (X t w)) ^ n) P := by
  obtain ⟨T,_,_,hPi,hCF⟩ := Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 Pi hX.1 hT
  let Y : NNReal → Omega → ℝ := fun s w => if s = 0 then 0 else X s w
  have hy : ProbabilityTheory.IsLevyProcess Y P := Kyprianou.Ch06.realLevyComponentsToPublished
    P X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2
  have hYeq := Kyprianou.Ch06.zeroTimeNormalisationAeEq P X hX.2.1
  have hYcf (s : NNReal) (xi : ℝ) :
      charFun (P.map (Y s)) xi = Complex.exp (((s:ℝ):ℂ) * levyTripleExponent T xi) := by
    have hEq : Y s =ᵐ[P] X s := hYeq.mono (fun _ hw => hw s)
    rw [Measure.map_congr hEq]
    exact hCF s xi
  let G (x : ℝ) := (1 + max 0 x) ^ n
  have hg0 (x : ℝ) : 0 ≤ G x := by dsimp [G]; positivity
  have hgM : Measurable G := by dsimp only [G]; fun_prop
  have hg : Kyprianou.Ch03.IsSubmultiplicative G := by
    refine ⟨hg0,1,zero_lt_one,?_⟩
    intro x y
    rw [one_mul]
    change (1+max 0 (x+y))^n ≤ (1+max 0 x)^n * (1+max 0 y)^n
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hs : max 0 (x+y) ≤ max 0 x + max 0 y :=
      max_le (by positivity) (add_le_add (le_max_right _ _) (le_max_right _ _))
    nlinarith [mul_nonneg (le_max_left 0 x) (le_max_left 0 y)]
  have hgBound (R : ℝ) (hR : 0 ≤ R) :
      ∃ M : ℝ, ∀ x : ℝ, |x| ≤ R → G x ≤ M := by
    refine ⟨(1+R)^n,fun x hx => ?_⟩
    have hm : max 0 x ≤ R := max_le hR ((le_abs_self x).trans hx)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  let S : Set ℝ := {x | 1 ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hInt : IntegrableOn G S T.levyMeasure := by
    rw [hPi]
    refine ⟨hgM.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let C : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^n)
    let f : ℝ → ℝ≥0∞ := (Ioi (1:ℝ)).indicator (fun x => ENNReal.ofReal (x^n))
    have hf : Measurable f := ((measurable_id.pow_const n).ennreal_ofReal).indicator measurableSet_Ioi
    have hLe (x : ℝ) : ‖G x‖ₑ ≤ C + C * f x := by
      rw [Real.enorm_eq_ofReal (hg0 x)]
      by_cases hx : 1 < x
      · have hx0 : 0 ≤ x := zero_le_one.trans hx.le
        have hfEq : f x = ENNReal.ofReal (x^n) := indicator_of_mem hx _
        rw [hfEq,show C = ENNReal.ofReal ((2:ℝ)^n) from rfl,← ENNReal.ofReal_mul (by positivity),← mul_pow]
        have he : ENNReal.ofReal (G x) ≤ ENNReal.ofReal ((2*x)^n) := by
          dsimp only [G]; rw [max_eq_right hx0]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) _)
        exact he.trans (le_add_left le_rfl)
      · have hfx : f x = 0 := indicator_of_notMem hx _
        rw [hfx,mul_zero,add_zero]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
          (by linarith [max_le (zero_le_one : (0:ℝ)≤1) (le_of_not_gt hx)]) _)
    have hSfin : Pi S < ⊤ := by
      have hBd (x : ℝ) : S.indicator (fun _ => (1:ℝ≥0∞)) x ≤ ENNReal.ofReal (min 1 (x^2)) := by
        by_cases hx : x ∈ S
        · have hx' : 1 ≤ |x| := hx
          have hh : 1 ≤ x^2 := by simpa only [sq_abs] using (one_le_pow₀ (n := 2) hx')
          simp [hx,min_eq_left hh]
        · simp [hx]
      have hh := lintegral_mono (μ := Pi) hBd
      rw [lintegral_indicator hS,lintegral_const,one_mul,Measure.restrict_apply_univ] at hh
      exact hh.trans_lt hT.2.1
    have hf_fin : (∫⁻ x, f x ∂Pi.restrict S) < ⊤ := by
      apply (lintegral_mono' Measure.restrict_le_self (f := f) (g := f) le_rfl).trans_lt
      simpa only [f,lintegral_indicator measurableSet_Ioi] using hBig
    apply (lintegral_mono hLe).trans_lt
    rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,lintegral_const_mul _ hf]
    apply ENNReal.add_lt_top.mpr
    exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSfin,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin⟩
  have hi := (Kyprianou.Ch03.submultiplicativeMomentsIffLargeJumpIntegral P Y hy
      T hYcf G hg hgM hgBound).mp hInt t ht
  have hi' : Integrable (fun w => G (X t w)) P := by simpa [Y,ht.ne'] using hi
  apply hi'.mono'
  · exact ((measurable_const.max (hX.1 t)).pow_const n).aestronglyMeasurable
  · exact Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (pow_nonneg (le_max_left (0:ℝ) _) _)]
      apply pow_le_pow_left₀ (le_max_left (0:ℝ) _)
      have hh := max_le (abs_nonneg (X t w)) (le_abs_self (X t w))
      linarith




private theorem lowerCapPreservesNegativeMeanForSomeFiniteCapV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsFiniteMeasure P]
    (Y : Omega → ℝ) (hY : Measurable Y)
    (hPos : Integrable (fun w => max 0 (Y w)) P)
    (hNeg : (∫⁻ w, ENNReal.ofReal (max 0 (Y w)) ∂P) <
      ∫⁻ w, ENNReal.ofReal (max 0 (-Y w)) ∂P) :
    ∃ K : ℕ, Integrable (fun w => max (-(K:ℝ)) (Y w)) P ∧
      (∫ w, max (-(K:ℝ)) (Y w) ∂P) < 0 := by
  let V (w : Omega) := max 0 (-Y w)
  let F (K : ℕ) (w : Omega) : ℝ := min (K:ℝ) (V w)
  have hV : Measurable V := measurable_const.max hY.neg
  have hFm (K : ℕ) : Measurable (F K) := measurable_const.min hV
  have hF0 (K : ℕ) (w : Omega) : 0 ≤ F K w :=
    le_min (Nat.cast_nonneg _) (le_max_left _ _)
  have hMon : Monotone (fun K : ℕ => fun w => ENNReal.ofReal (F K w)) := by
    intro i j hij w
    exact ENNReal.ofReal_le_ofReal (min_le_min_right _ (by exact_mod_cast hij))
  have hPoint (w : Omega) : (⨆ K : ℕ, ENNReal.ofReal (F K w)) = ENNReal.ofReal (V w) := by
    apply le_antisymm (iSup_le (fun K => ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    obtain ⟨K,hK⟩ := exists_nat_ge (V w)
    have hh : ENNReal.ofReal (F K w) = ENNReal.ofReal (V w) := by
      rw [show F K w = V w from min_eq_right hK]
    exact hh.symm.le.trans (le_iSup (fun K : ℕ => ENNReal.ofReal (F K w)) K)
  have hSum : (⨆ K : ℕ, ∫⁻ w, ENNReal.ofReal (F K w) ∂P) =
      ∫⁻ w, ENNReal.ofReal (V w) ∂P := by
    rw [← lintegral_iSup (fun K => (hFm K).ennreal_ofReal) hMon]
    exact lintegral_congr hPoint
  have hLt : (∫⁻ w, ENNReal.ofReal (max 0 (Y w)) ∂P) <
      ⨆ K : ℕ, ∫⁻ w, ENNReal.ofReal (F K w) ∂P := by rw [hSum]; exact hNeg
  obtain ⟨K,hK⟩ := lt_iSup_iff.mp hLt
  have hFi : Integrable (F K) P := by
    apply (integrable_const (K:ℝ)).mono' (hFm K).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hF0 K w)]
      exact min_le_left _ _
  have hId (w : Omega) : max (-(K:ℝ)) (Y w) = max 0 (Y w)- F K w := by
    by_cases h : 0 ≤ Y w
    · simp only [F,V,max_eq_right h,max_eq_left (neg_nonpos.mpr h),min_eq_right (Nat.cast_nonneg _),sub_zero]
      exact max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg K)).trans h)
    · have h' : Y w ≤ 0 := le_of_not_ge h
      rw [show F K w = min (K:ℝ) (-Y w) from by simp [F,V,neg_nonneg.mpr h']]
      rw [max_eq_left h',zero_sub]
      by_cases hk : (K:ℝ) ≤ -Y w
      · rw [min_eq_left hk,max_eq_left (by linarith)]
      · rw [min_eq_right (le_of_not_ge hk),neg_neg,max_eq_right (by linarith [lt_of_not_ge hk])]
  have hlt : (∫ w, max 0 (Y w) ∂P) < ∫ w, F K w ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal hPos (Eventually.of_forall fun _ => le_max_left _ _),
      ← ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall (hF0 K))] at hK
    exact lt_of_not_ge (fun he => (not_le_of_gt hK) (ENNReal.ofReal_le_ofReal he))
  refine ⟨K,?_ ,?_⟩
  · exact (hPos.sub hFi).congr (Eventually.of_forall fun w => (hId w).symm)
  · simp_rw [hId]
    rw [integral_sub hPos hFi]
    exact sub_neg.mpr hlt


theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hBounded : ∀ᵐ w ∂P, ∃ M : ℝ, ∀ t : NNReal, X t w ≤ M)
    (k : ℕ) (hk : 2 ≤ k)
    (hBig : (∫⁻ x in Ioi 1, ENNReal.ofReal (x^k) ∂Pi) < ⊤) :
    Integrable (fun w => (sSup {y : ℝ | ∃ t : NNReal, y = X t w})^(k-1)) P := by
  let S (w : Omega) := sSup {y : ℝ | ∃ t : NNReal, y = X t w}
  have hMeas : AEMeasurable S P := levyBoundedUltimateSupremumHasMeasurableVersionV1 P X hX hBounded
  let d := k-2
  let p := d+1
  have hdk : d+2 = k := by dsimp [d]; omega
  have hpk : p+1 = k := by dsimp [p]; omega
  have hkp : k-1 = p := by dsimp [p]; omega
  have hp : 0 < p := by dsimp [p]; omega
  change Integrable (fun w => (S w)^(k-1)) P
  rw [hkp]
  by_cases hNon : Kyprianou.Ch07.IsNontrivialLevyProcess P X
  swap
  · apply (integrable_const (0:ℝ)).congr
    filter_upwards [trivialLevyPathsAreIdenticallyZeroAEV1 P X hX hNon] with w hw
    have hS : {y : ℝ | ∃ t : NNReal, y = X t w} = {0} := by
      ext y
      simp only [mem_setOf_eq,mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl⟩
        exact hw t
      · rintro rfl
        exact ⟨0,(hw 0).symm⟩
    change 0 = (sSup {y : ℝ | ∃ t : NNReal, y = X t w})^p
    rw [hS,csSup_singleton,zero_pow hp.ne']
  let Y (w : Omega) := max 0 (X 1 w)
  have hYm : Measurable Y := measurable_const.max (hX.1 1)
  have hYiK : Integrable (fun w => (Y w)^k) P :=
    realLevyPositiveMarginalPowerMomentFromLargePositiveJumpsV1 P X b sigma2 Pi hX hT k hBig 1 zero_lt_one
  have hY0 (w : Omega) : 0 ≤ Y w := le_max_left _ _
  have hYi1 : Integrable Y P := by
    have hK : Integrable (fun w => |Y w|^k) P := by simpa only [abs_of_nonneg (hY0 _)] using hYiK
    have h := integrableLowerAbsolutePowerOfHigherV1 P Y hYm k 1 (by omega) hK
    simpa only [pow_one,abs_of_nonneg (hY0 _)] using h
  have hon (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_right hx]
    · rw [max_eq_left (le_of_not_ge hx),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]
  have hPosEq : Kyprianou.Ch07.positiveMeanPart P X = (∫⁻ w, ENNReal.ofReal (Y w) ∂P) :=
    lintegral_congr (fun w => (hon (X 1 w)).symm)
  have hNegEq : Kyprianou.Ch07.negativeMeanPart P X = (∫⁻ w, ENNReal.ofReal (max 0 (-X 1 w)) ∂P) :=
    lintegral_congr (fun w => (hon (-X 1 w)).symm)
  have hFin : Kyprianou.Ch07.positiveMeanPart P X < ⊤ := by
    rw [hPosEq,← ofReal_integral_eq_lintegral_ofReal hYi1 (Eventually.of_forall hY0)]
    exact ENNReal.ofReal_lt_top
  have hNeg := boundedNontrivialLevyPathsHaveStrictNegativeExtendedMeanV1 P X hX hNon hFin hBounded
  rw [hPosEq,hNegEq] at hNeg
  obtain ⟨K,hKi,hKneg⟩ := lowerCapPreservesNegativeMeanForSomeFiniteCapV1
    P (X 1) (hX.1 1) hYi1 hNeg
  let eps := -(∫ w, max (-(K:ℝ)) (X 1 w) ∂P)/2
  have heps : 0 < eps := by dsimp only [eps]; linarith
  let Z (w : Omega) := max (-(K:ℝ)) (X 1 w)+eps
  have hZm : Measurable Z := (measurable_const.max (hX.1 1)).add measurable_const
  have hZN : (∫ w, Z w ∂P) < 0 := by
    have hAdd : (∫ w, Z w ∂P) =
        (∫ w, max (-(K:ℝ)) (X 1 w) ∂P) + ∫ _ : Omega, eps ∂P :=
      integral_add hKi (integrable_const _)
    rw [hAdd,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    dsimp only [eps]
    linarith
  have hZi : Integrable (fun w => |Z w|^(d+2)) P := by
    rw [hdk]
    let c : ℝ := (K:ℝ)+eps
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hAbs : Integrable (fun w => |Y w|^k) P := by simpa only [abs_of_nonneg (hY0 _)] using hYiK
    have h := lindleySuccessorIntegrablePowerFromAbsolutePowersV1 P Y (fun _ => c) hYm
      measurable_const k hAbs (integrable_const _)
    apply h.mono' ((hZm.abs.pow_const _).aestronglyMeasurable)
    apply Eventually.of_forall
    intro w
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),max_eq_right (add_nonneg (hY0 w) hc)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply abs_le.mpr
    constructor
    · have hZLower : -(K:ℝ) ≤ Z w :=
        (le_max_left _ _).trans (le_add_of_nonneg_right heps.le)
      have hh := hY0 w
      dsimp only [c]
      linarith
    · have hYUpper : max (-(K:ℝ)) (X 1 w) ≤ Y w :=
        max_le ((neg_nonpos.mpr (Nat.cast_nonneg K)).trans (hY0 w)) (le_max_right _ _)
      have hK0 : 0 ≤ (K:ℝ) := Nat.cast_nonneg K
      dsimp only [Z,c]
      linarith
  let path (w : Omega) (t : NNReal) := X t w
  let F (j : ℕ) (w : Omega) := forwardLindleyMaximumV1 j
    (adjustedCappedPathIncrementV1 (K:ℝ) eps (path w))
  have hPath : Measurable path := measurable_pi_lambda _ hX.1
  have hF (j : ℕ) : Measurable (F j) := (measurable_forwardLindleyMaximumV1 j).comp
    ((measurable_adjustedCappedPathIncrementsV1 (K:ℝ) eps).comp hPath)
  obtain ⟨C,hC0,hC⟩ := cappedAdjustedSkeletonPrefixMomentsUniformV1 P X hX (K:ℝ) eps
    (Nat.cast_nonneg _) heps.le d hZi hZN
  obtain ⟨M,hMm,hM0,hMi,hMdom⟩ := uniformlyBoundedIncreasingPowerMeansGiveMeasurableEnvelopeV1
    P F hF (fun j w => forwardLindleyMaximumNonnegativeV1 j _) (fun w => forwardLindleyMaximumMonotoneV1 _)
    p hp C (fun j => (hC j).1) (fun j => (hC j).2)
  let shift (j : ℕ) (w : Omega) (t : NNReal) := X ((j:NNReal)+t) w-X j w
  let B (j : ℕ) (w : Omega) := measurablePathUpperMaximumV1 1 (shift j w)
  let G := measurablePathUpperMaximumV1 1
  have hG : Measurable G := measurable_measurablePathUpperMaximumV1 1
  have hSh (j : ℕ) : Measurable (shift j) :=
    measurable_pi_lambda _ fun t => (hX.1 ((j:NNReal)+t)).sub (hX.1 j)
  have hBm (j : ℕ) : Measurable (B j) := hG.comp (hSh j)
  have hB0 (j : ℕ) (w : Omega) : 0 ≤ B j w := ENNReal.toReal_nonneg
  have hShiftLaw (j : ℕ) : P.map (shift j) = P.map path := by
    simpa [path,shift] using Bridges.chapterSixRawNaturalRestrictedShiftLawV2 P X hX
      (j:NNReal) univ MeasurableSet.univ
  have hIdent (j : ℕ) : IdentDistrib (B j) (B 0) P P := by
    refine ⟨(hBm j).aemeasurable,(hBm 0).aemeasurable,?_⟩
    change P.map (G ∘ shift j) = P.map (G ∘ shift 0)
    rw [← Measure.map_map hG (hSh j),← Measure.map_map hG (hSh 0),hShiftLaw,hShiftLaw]
  have hB0Eq : B 0 =ᵐ[P] runningMaximum X 1 := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hzero hcad
    have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (path w)
      (fun u => (hcad u).1) (fun u => by
        rcases (hcad u).2 with h|h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) (1:NNReal)
    have he : shift 0 w = path w := by
      funext t
      simp [shift,path,hzero]
    change measurablePathUpperMaximumV1 1 (shift 0 w) = runningMaximum X 1 w
    rw [he]
    exact measurablePathUpperMaximumEqualsGenuineV1 (path w) hzero (fun u => (hcad u).1) 1 hb
  have hBiK : Integrable (fun w => (B 0 w)^k) P := by
    apply (realLevyUnitSupremumPositivePowerMomentV1 P X hX k (by omega) hYiK).congr
    exact hB0Eq.symm.mono fun w hw => congrArg (fun x : ℝ => x^k) hw
  have hBiP : Integrable (fun w => (B 0 w)^p) P := by
    have hAbs : Integrable (fun w => |B 0 w|^k) P := by simpa only [abs_of_nonneg (hB0 0 _)] using hBiK
    have h := integrableLowerAbsolutePowerOfHigherV1 P (B 0) (hBm 0) k p (by omega) hAbs
    simpa only [abs_of_nonneg (hB0 0 _)] using h
  obtain ⟨R,hRm,hR0,hRi,hRdom⟩ := linearlyPenalizedIdenticallyDistributedEnvelopeHasOneLessMomentV1
    P B hBm hB0 hIdent p hp eps heps hBiP (by simpa only [hpk] using hBiK)
  have hSumI : Integrable (fun w => (M w+R w)^p) P := by
    have hm : Integrable (fun w => |M w|^p) P := by simpa only [abs_of_nonneg (hM0 _)] using hMi
    have hr : Integrable (fun w => |R w|^p) P := by simpa only [abs_of_nonneg (hR0 _)] using hRi
    have hi := lindleySuccessorIntegrablePowerFromAbsolutePowersV1 P M R hMm hRm p hm hr
    simpa only [max_eq_right (add_nonneg (hM0 _) (hR0 _))] using hi
  apply hSumI.mono' ((hMeas.pow_const p).aestronglyMeasurable)
  filter_upwards [hMdom,hRdom,hX.2.1,hX.2.2.2.2,hBounded] with w hMw hRw hzero hcad hb
  have hAll (t : NNReal) : X t w ≤ M w+R w := by
    let j := Nat.floor (t:ℝ)
    have hLower : (j:NNReal) ≤ t := by
      exact_mod_cast (Nat.floor_le (NNReal.coe_nonneg t) : (j:ℝ) ≤ (t:ℝ))
    have hUpper : t ≤ (j:NNReal)+1 := by
      exact_mod_cast (Nat.lt_floor_add_one (t:ℝ)).le
    have hts : t-(j:NNReal) ≤ 1 := tsub_le_iff_right.mpr (by simpa [add_comm] using hUpper)
    have hBlock := cadlagPathIncrementBlockBoundByMeasurableMaximumV1 (path w)
      (fun u => (hcad u).1) (fun u => (hcad u).2) j (t-(j:NNReal)) hts
    rw [add_tsub_cancel_of_le hLower] at hBlock
    change X t w - X j w ≤ B j w at hBlock
    have hSk := (adjustedCappedSkeletonPrefixDominatesLinearActualSkeletonV1 (path w) hzero
      (K:ℝ) eps j).trans (hMw j)
    change X j w + eps*j ≤ M w at hSk
    linarith [hRw j]
  have hMax0 : 0 ≤ S w := by
    obtain ⟨H,hH⟩ := hb
    change 0 ≤ sSup {y : ℝ | ∃ t : NNReal, y = X t w}
    refine le_csSup ⟨H,?_⟩ ⟨0,hzero.symm⟩
    rintro _ ⟨t,rfl⟩
    exact hH t
  have hMaxLe : S w ≤ M w+R w := by
    have hSNon : {y : ℝ | ∃ t : NNReal, y = X t w}.Nonempty := ⟨0,⟨0,hzero.symm⟩⟩
    exact csSup_le hSNon (by rintro _ ⟨t,rfl⟩; exact hAll t)
  rw [Real.norm_of_nonneg (pow_nonneg hMax0 _)]
  exact pow_le_pow_left₀ hMax0 hMaxLe _
