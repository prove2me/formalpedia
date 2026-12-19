-- Prove2me | solution 1 for DynThreshRD.influence_joint_clt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:42:50.011943+00:00
-- url     : https://prove2.me/submissions/f5852a43-2c4a-4559-b1e5-99e7b813d087
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7d.hex_0a.Thm_DynThreshRD_influence_lindeberg
import Theorems.hex_b3.hex_bb.Thm_VRAccelCLT_lemma_6
import Theorems.hex_1e.hex_3c.Thm_DynThreshRD_influence_covariance_limit
import Theorems.hex_c7.hex_be.Thm_DynThreshRD_asymptotic_linearity
open MeasureTheory ProbabilityTheory Filter Finset VRAccelCLT DynThreshRD
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal NNReal
noncomputable section
private abbrev E := EuclideanSpace ℝ (Fin 2)

-- Realize all the rows on one infinite product so that the martingale CLT applies.
private lemma iid_clt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ℕ → Ω → E) (S : Matrix (Fin 2) (Fin 2) ℝ) (mg : ∀ n, Measurable (g n))
    (hmean : ∀ n, ∫ ω, g n ω ∂μ = 0)
    (hbound : ∃ C : ℝ≥0, ∀ n : ℕ, (n : ℝ≥0∞) * ∫⁻ ω, ‖g n ω‖ₑ ^ 2 ∂μ ≤ C)
    (hcov : ∀ i j, Tendsto (fun n : ℕ => (n : ℝ)*∫ ω, g n ω i * g n ω j ∂μ) atTop (𝓝 (S i j)))
    (htail : ∀ ε > 0, Tendsto (fun n : ℕ => (n : ℝ)*∫ ω,
      {ω' | ε ≤ ‖g n ω'‖}.indicator (fun ω' => ‖g n ω'‖ ^ 2) ω ∂μ) atTop (𝓝 0)) :
    TendstoInDistribution (fun n (D : Fin n → Ω) => ∑ i, g n (D i)) atTop id
      (fun n => Measure.pi fun _ : Fin n => μ) (multivariateGaussian 0 S) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let ξ (n t : ℕ) (ω : ℕ → Ω) := g n (ω t)
  have hm (n t : ℕ) : Measurable (ξ n t) := (mg n).comp (measurable_pi_apply t)
  have hInt {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] (t : ℕ) (F : Ω → B)
      (hF : Measurable F) : ∫ ω, F (ω t) ∂P = ∫ x, F x ∂μ := by
    rw [← integral_map (measurable_pi_apply t).aemeasurable hF.aestronglyMeasurable]
    rw [show P.map (fun ω => ω t) = μ from Measure.infinitePi_map_eval _ t]
  have hcond {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
      (n t : ℕ) (F : E → B) (hF : Measurable F) :
      P[fun ω => F (ξ n t ω) | rowPast ξ n t] =ᵐ[P] fun _ => ∫ x, F (g n x) ∂μ := by
    have hle (j : ℕ) := (hm n j).comap_le
    have hle' : rowPast ξ n t ≤ (inferInstance : MeasurableSpace (ℕ → Ω)) := iSup_le fun i => iSup_le fun _ => hle i
    have hind : iIndepFun (ξ n) P := iIndepFun_infinitePi (fun _ => mg n)
    have hdis : Disjoint ({t} : Set ℕ) (↑(Ico 1 t) : Set ℕ) := by simp
    have hInd := indep_iSup_of_disjoint hle hind hdis
    rw [_root_.iSup_singleton] at hInd
    have hh := condExp_indep_eq (hle t) hle'
      ((hF.comp (comap_measurable (ξ n t))).stronglyMeasurable) hInd
    exact hh.trans (Eventually.of_forall fun _ => hInt t (fun x => F (g n x)) (hF.comp (mg n)))
  obtain ⟨C,hC⟩ := hbound
  have H := lemma_6 P ξ S (fun n t _ _ => hm n t)
    (fun n t _ _ => by
      filter_upwards [hcond n t id measurable_id] with ω hω
      exact hω.trans (hmean n))
    (by
      refine ⟨C,fun n hn => ?_⟩
      have eq (t : ℕ) : (∫⁻ ω, ‖ξ n t ω‖ₑ ^ 2 ∂P) = ∫⁻ x, ‖g n x‖ₑ ^ 2 ∂μ := by
        change ∫⁻ ω, (fun x => ‖g n x‖ₑ ^ 2) (ω t) ∂P = _
        rw [← lintegral_map ((mg n).enorm.pow_const 2) (measurable_pi_apply t)]
        rw [show P.map (fun ω => ω t) = μ from Measure.infinitePi_map_eval _ t]
      change ∑ t ∈ Icc 1 n, (∫⁻ ω, ‖ξ n t ω‖ₑ ^ 2 ∂P) ≤ C
      simpa [eq, nsmul_eq_mul] using hC n)
    (fun i j => by
      have eq (n t : ℕ) : (∫ ω, ξ n t ω i * ξ n t ω j ∂P) = ∫ ω, g n ω i * g n ω j ∂μ :=
        hInt t (fun x => g n x i * g n x j) (by fun_prop)
      simpa [eq,nsmul_eq_mul] using hcov i j)
    (by
      have eq (n t : ℕ) (i j : Fin 2) :
          ∫ ω, |(∫ ω', ξ n t ω' i * ξ n t ω' j ∂P) -
            (P[fun ω' => ξ n t ω' i * ξ n t ω' j | rowPast ξ n t]) ω| ∂P = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hcond n t (fun v => v i*v j) (by fun_prop)] with ω hω
        rw [hω,hInt t (fun v => g n v i*g n v j) (by fun_prop)]
        simp
      simp [eq])
    (fun ε hε => by
      have eq (n t : ℕ) : (∫ ω, {ω' | ε ≤ ‖ξ n t ω'‖}.indicator (fun ω' => ‖ξ n t ω'‖^2) ω ∂P) =
          ∫ ω, {ω' | ε ≤ ‖g n ω'‖}.indicator (fun ω' => ‖g n ω'‖^2) ω ∂μ := by
        simpa only [ξ,Set.indicator,Set.mem_setOf_eq] using hInt t
          ({x | ε ≤ ‖g n x‖}.indicator (fun x => ‖g n x‖^2))
          (((mg n).norm.pow_const 2).indicator (measurableSet_le measurable_const (mg n).norm))
      simpa [eq,nsmul_eq_mul] using htail ε hε)
  let π (n : ℕ) (ω : ℕ → Ω) (i : Fin n) := ω (1 + (i:ℕ))
  have hp (n : ℕ) : P.map (π n) = Measure.pi (fun _ : Fin n => μ) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) (f := fun i : Fin n => 1 + (i:ℕ))
      (fun i j h => Fin.ext (Nat.add_left_cancel h))
  have hs (n : ℕ) : Measurable (fun D : Fin n → Ω => ∑ i, g n (D i)) := by fun_prop
  have hsum (n : ℕ) (ω : ℕ → Ω) : ∑ t ∈ Icc 1 n, ξ n t ω = ∑ i : Fin n, g n (π n ω i) := by
    have he : Icc 1 n = Ico 1 (n+1) := by ext i; simp
    rw [he, Finset.sum_Ico_eq_sum_range]
    simpa [ξ,π] using (Fin.sum_univ_eq_sum_range (fun k => g n (ω (1+k))) n).symm
  refine ⟨fun n => (hs n).aemeasurable,H.aemeasurable_limit,?_⟩
  apply H.tendsto.congr
  intro n
  apply Subtype.ext
  symm
  change (Measure.pi _).map _ = P.map _
  rw [← hp n, Measure.map_map (hs n) (by dsimp [π]; fun_prop)]
  exact congrArg (fun F => P.map F) (funext fun ω => (hsum n ω).symm)

-- Coordinate measurability, following the accepted proof of Theorem 4.
private theorem measurable_Zt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Zt ω t) :=
  measurable_fst.comp (measurable_pi_apply (t + 1))
private theorem measurable_kw (K : ℝ → ℝ) (h c : ℝ) (hK : Continuous K) : Measurable (kw K h c) := by
  unfold kw
  refine Measurable.ite (measurableSet_singleton ⊥) measurable_const ?_
  exact hK.measurable.comp (((measurable_ereal_toReal.sub_const c).abs).div_const h)
private theorem measurable_Kh (K : ℝ → ℝ) (h c : ℝ) (hK : Continuous K) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => Kh K h c (Zt ω t)) :=
  ((measurable_kw K h c hK).div_const h).comp (measurable_Zt t)
private theorem measurable_At (t : ℕ) : Measurable (fun ω : ℕ → Obs => At ω t) := by
  have h1 : Measurable (fun ω : ℕ → Obs => (ω (t + 1)).2.1) :=
    measurable_snd.fst.comp (measurable_pi_apply (t + 1))
  exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp h1
private theorem measurable_Yt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Yt ω t) :=
  measurable_snd.snd.comp (measurable_pi_apply (t + 1))
private theorem measurable_Rat (R : Resp) (t : ℕ) : Measurable (fun ω : ℕ → Obs => R.at ω t) := by
  cases R
  · exact measurable_Yt t
  · exact measurable_At t
private theorem measurable_Ut (h c : ℝ) (t : ℕ) : Measurable (fun ω : ℕ → Obs => Ut h c ω t) :=
  ((measurable_ereal_toReal.comp (measurable_Zt t)).sub_const c).div_const h
private theorem measurable_Gam (γ : ℝ) (Tn : ℕ) (R : Resp) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => Gam γ Tn R ω t) := by
  unfold Gam
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul (measurable_Rat R (t + s))
private theorem measurable_Xreg (h c : ℝ) (t : ℕ) (k : Fin 3) :
    Measurable (fun ω : ℕ → Obs => Xreg h c ω t k) := by
  fin_cases k
  · exact measurable_At t
  · exact measurable_Ut h c t
  · exact (measurable_At t).mul (measurable_Ut h c t)

private lemma measPsi (M : Model) (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) (R : Resp)
    (hK : Continuous K) : Measurable (psiN M γ c K h Tn R) := by
  unfold psiN Matrix.mulVec dotProduct
  have hm := measurable_Kh K h c hK
  have hx := measurable_Xreg h c
  have hg := measurable_Gam γ Tn R
  fun_prop

private lemma pair_sq (x y : ℝ) : ‖pair x y‖^2 = x*x + y*y := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [pair,pow_two]

private lemma pair_meas {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) : Measurable (fun ω => pair (x ω) (y ω)) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  exact measurable_pi_lambda _ (fun i => by fin_cases i <;> first | exact hx | exact hy)

theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    ConvInDistNormal2 (sampleLaw M c)
      (fun n D => 1 / Real.sqrt (n : ℝ) * ∑ i, psiN M γ c K (h n) (Tn n) .Y (D i))
      (fun n D => 1 / Real.sqrt (n : ℝ) * ∑ i, psiN M γ c K (h n) (Tn n) .A (D i))
      !![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
         VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A] := by
  classical
  let P := law M c
  let v (n : ℕ) := psiN M γ c K (h n) (Tn n)
  let W (n : ℕ) (ω : ℕ → Obs) := pair (v n .Y ω) (v n .A ω)
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
         VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A]
  obtain ⟨_,_,_,h5,_⟩ := hcond.1.1.2.2.2.1
  have mv (n R) : Measurable (v n R) := measPsi _ _ _ _ _ _ _ h5.1.1
  have mw (n) : Measurable (W n) := pair_meas (mv n .Y) (mv n .A)
  obtain ⟨hsq,hcov⟩ := influence_covariance_limit M T γ c f K h Tn hcond
  have hcv (i j : Fin 2) : Tendsto (fun n => ∫ ω, W n ω i * W n ω j ∂P) atTop (𝓝 (S i j)) := by
    fin_cases i <;> fin_cases j
    · exact hcov .Y .Y
    · exact hcov .Y .A
    · change Tendsto (fun n => ∫ ω, v n .A ω * v n .Y ω ∂P) _ _
      simp_rw [mul_comm (v _ .A _)]
      exact hcov .Y .A
    · exact hcov .A .A
  have hnorm (n) (hn : ∀ R, MemLp (v n R) 2 P) :
      Integrable (fun ω => ‖W n ω‖^2) P ∧
      (∫ ω, ‖W n ω‖^2 ∂P) = (∫ ω, v n .Y ω*v n .Y ω ∂P) + ∫ ω, v n .A ω*v n .A ω ∂P := by
    simp only [W,pair_sq]
    have hY := (hn .Y).integrable_mul (hn .Y)
    have hA := (hn .A).integrable_mul (hn .A)
    exact ⟨hY.add hA,integral_add hY hA⟩
  let C := |S 0 0 + S 1 1| + 1
  have hc : ∀ᶠ n in atTop, (∫ ω, ‖W n ω‖^2 ∂P) ≤ C := by
    have ltC : S 0 0 + S 1 1 < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
    filter_upwards [(((hcv 0 0).add (hcv 1 1)).eventually_lt_const ltC), hsq] with n hn hsn
    exact (hnorm n hsn).2 ▸ hn.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hsq.and hc).and (eventually_gt_atTop 0))
  let r (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
  let g (n : ℕ) (ω : ℕ → Obs) := if N ≤ n then r n • W n ω else (0 : E)
  have mr (n) : Measurable (g n) := by
    by_cases hn : N ≤ n
    · simp only [g,hn,if_true]
      fun_prop
    · simpa [g,hn] using (measurable_const : Measurable (fun _ : ℕ → Obs => (0 : E)))
  have rsq (n) (hn : N ≤ n) : (n:ℝ)*(r n)^2 = 1 := by
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hN n hn).2
    simp [r,inv_pow,Real.sq_sqrt hn'.le,hn'.ne']
  have scaled (n) (hn : N ≤ n) (F : (ℕ → Obs) → ℝ) :
      (n:ℝ)*(∫ ω, (r n)^2 * F ω ∂P) = ∫ ω, F ω ∂P := by
    rw [integral_const_mul,← mul_assoc,rsq n hn,one_mul]
  have normg (n) (hn : N ≤ n) (ω) : ‖g n ω‖^2 = (r n)^2 * ‖W n ω‖^2 := by
    simp [g,hn,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have H := iid_clt P g S mr (fun n => by
    by_cases hn : N ≤ n
    · simp only [g,hn,if_true,integral_smul]
      suffices (∫ ω, W n ω ∂P) = 0 by rw [this,smul_zero]
      have hi (i : Fin 2) : Integrable (fun ω => W n ω i) P := by
        fin_cases i
        · exact ((hN n hn).1.1 .Y).integrable one_le_two
        · exact ((hN n hn).1.1 .A).integrable one_le_two
      ext i
      rw [eval_integral_piLp hi i]
      fin_cases i
      · exact (asymptotic_linearity M T γ c f K h Tn hcond.1 .Y).2.1 n
      · exact (asymptotic_linearity M T γ c f K h Tn hcond.1 .A).2.1 n
    · simp [g,hn])
    (by
      refine ⟨C.toNNReal,fun n => ?_⟩
      by_cases hn : N ≤ n
      · have hi : Integrable (fun ω => ‖g n ω‖^2) P := by
          simp_rw [normg n hn]
          exact (hnorm n (hN n hn).1.1).1.const_mul _
        have he := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => sq_nonneg _)
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at he
        rw [← he,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        simp_rw [normg n hn]
        rw [scaled n hn]
        exact ENNReal.ofReal_le_ofReal (hN n hn).1.2
      · simp [g,hn])
    (fun i j => (hcv i j).congr' (by
      filter_upwards [eventually_ge_atTop N] with n hn
      have he (ω) : g n ω i*g n ω j = r n^2 * (W n ω i*W n ω j) := by
        simp [g,hn,PiLp.smul_apply,smul_eq_mul]; ring
      simp_rw [he, scaled n hn]))
    (fun ε hε => (influence_lindeberg M T γ c f K h Tn hcond ε hε).congr' (by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr (hN n hn).2)
      have hind (ω) : {ω' | ε ≤ ‖g n ω'‖}.indicator (fun ω' => ‖g n ω'‖^2) ω =
          r n^2 * {ω' | ε * Real.sqrt (n:ℝ) ≤ ‖W n ω'‖}.indicator (fun ω' => ‖W n ω'‖^2) ω := by
        have heq : ε ≤ ‖g n ω‖ ↔ ε * Real.sqrt (n:ℝ) ≤ ‖W n ω‖ := by
          simp [g,hn,r,norm_smul,abs_of_pos hr, Real.norm_eq_abs, ← div_eq_inv_mul,le_div_iff₀ hr]
        by_cases hc' : ε ≤ ‖g n ω‖
        · simp [Set.indicator_of_mem,hc',heq.mp hc',normg n hn]
        · simp [hc',heq.not.mp hc']
      simp_rw [hind,scaled n hn]
      rfl))
  have hsum (n) (D : Sample n) : ∑ i, r n • W n (D i) =
      pair (1 / Real.sqrt (n:ℝ)*∑ i, v n .Y (D i)) (1/Real.sqrt (n:ℝ)*∑ i, v n .A (D i)) := by
    ext j
    fin_cases j <;> simp [PiLp.smul_apply, W,pair,r,Finset.mul_sum,one_div]
  refine ⟨fun n => ?_,H.aemeasurable_limit,H.tendsto.congr' ?_⟩
  · apply Measurable.aemeasurable
    apply pair_meas <;> exact measurable_const.mul (Finset.measurable_sum _ fun i _ => (mv n _).comp (measurable_pi_apply i))
  · filter_upwards [eventually_ge_atTop N] with n hn
    apply Subtype.ext
    change (sampleLaw M c n).map _ = (sampleLaw M c n).map _ 
    congr 1
    funext D
    simpa [g,hn] using hsum n D
