-- Prove2me | solution 1 for FourierNeuralOperator.fno_universal_reduction_to_l2
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T01:48:11.504258+00:00
-- url     : https://prove2.me/submissions/b89a94d8-d079-4526-ab17-ea092341c5fd

import Mathlib
import Definitions.hex_21.hex_3a.Def_FourierNeuralOperator_Basic

section
open MeasureTheory Set FourierNeuralOperator
open scoped Pointwise

namespace AetherFourier
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable def representative {d : ℕ} (t : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  (2*Real.pi) • ((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val)

theorem representative_coe {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, x i ∈ Ioc (0:ℝ) 1) :
    representative (fun i => (x i : UnitAddCircle)) = (2*Real.pi) • x := by
  unfold representative
  congr 1
  funext i
  change ((AddCircle.equivIoc 1 0 (x i : UnitAddCircle)).val) = x i
  apply AddCircle.equivIoc_coe_of_mem
  simpa using hx i

theorem char_scale {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) = fourierChar k ((2*Real.pi) • x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, div_one,
    fourierChar,pairing,Complex.ofReal_sum,Finset.sum_mul,← Complex.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,Complex.ofReal_one,div_one]
  ring

theorem integral_transport {d : ℕ} (F : (Fin d → ℝ) → ℂ) :
    ∫ t : UnitAddTorus (Fin d), F (representative t) =
      ((((2*Real.pi)^d)⁻¹:ℝ):ℂ) * ∫ x in torusBox d, F x := by
  let U : Set (Fin d → ℝ) := Icc 0 1
  let V : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (0:ℝ) 1}
  have P : 0 < 2*Real.pi := by positivity
  have ea : V =ᵐ[volume] U := by
    have ev : V = Set.univ.pi (fun _ : Fin d => Ioc (0:ℝ) 1) := by ext y; simp [V]
    rw [ev, volume_pi]
    simpa only [U,Pi.zero_apply,Pi.one_apply] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
        (f := (0:Fin d → ℝ)) (g := (1:Fin d → ℝ)))
  have he : (2*Real.pi) • U = torusBox d := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ P.ne']
    change ((∀ i, 0 ≤ (2*Real.pi)⁻¹ * x i) ∧ ∀ i, (2*Real.pi)⁻¹*x i ≤ 1) ↔
      ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 2*Real.pi)
    simp only [← div_eq_inv_mul,le_div_iff₀ P,zero_mul,div_le_one P]
  rw [UnitAddTorus.integral_preimage (fun t : UnitAddTorus (Fin d) => F (representative t)) (0 : Fin d → ℝ)]
  simp only [Pi.zero_apply,zero_add]
  change ∫ x in V, F (representative (fun i => (x i:UnitAddCircle))) = _
  calc
    _ = ∫ x in V, F ((2*Real.pi) • x) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
      intro x hx
      exact congrArg F (representative_coe x hx)
    _ = ∫ x in U, F ((2*Real.pi) • x) := by rw [Measure.restrict_congr_set ea]
    _ = _ := by
      rw [Measure.setIntegral_comp_smul volume F U P.ne',he]
      simp [Module.finrank_pi,abs_of_pos (inv_pos.mpr (pow_pos P _)),Algebra.smul_def]

theorem coeff_transport {d : ℕ} {ι : Type} (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
    UnitAddTorus.mFourierCoeff (fun t => (v (representative t) i : ℂ)) k =
       fourierCoeff v k i := by
  unfold UnitAddTorus.mFourierCoeff FourierNeuralOperator.fourierCoeff
  rw [← integral_transport (fun x => (v x i : ℂ)*fourierChar (-k) x)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let x := (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val
  have h : (fun i => (x i : UnitAddCircle)) = t :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
  change (UnitAddTorus.mFourier (-k) t) * _ = _ * _
  rw [← h, char_scale]
  rw [h]
  exact mul_comm _ _
end AetherFourier
namespace AetherFourier
open MeasureTheory Set FourierNeuralOperator
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem representative_measurable {d : ℕ} : Measurable (@representative d) := by
  unfold representative
  exact (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).measurable).const_smul (2*Real.pi)

theorem map_representative {d : ℕ} :
    (volume : Measure (UnitAddTorus (Fin d))).map representative =
      ENNReal.ofReal (((2*Real.pi)^d)⁻¹) • torusMeasure d := by
  classical
  have hbox : IsCompact (torusBox d) := isCompact_Icc
  letI : IsFiniteMeasure (torusMeasure d) := ⟨by simpa [torusMeasure] using hbox.measure_lt_top (μ := volume)⟩
  ext s hs
  rw [Measure.map_apply representative_measurable hs,Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  let B := representative ⁻¹' s
  let F : (Fin d → ℝ) → ℂ := s.indicator (fun _ => (1:ℂ))
  have eq : (fun t : UnitAddTorus (Fin d) => F (representative t)) = B.indicator (fun _ => (1:ℂ)) := by
    funext t
    by_cases ht : representative t ∈ s <;> simp [F,B,ht]
  have h := integral_transport F
  rw [eq,integral_indicator_const _ (representative_measurable hs)] at h
  change _ = _ * ∫ x, s.indicator (fun _ => (1:ℂ)) x ∂torusMeasure d at h
  rw [integral_indicator_const _ hs] at h
  have hr := congrArg Complex.re h
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re,← Complex.ofReal_mul] at hr
  simpa [B,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2*Real.pi)^d)⁻¹),Measure.real] using hr

theorem box_parseval {d : ℕ} {ι : Type} (v : TorusFun d ι) (hv : MemL2 v) (i : ι) :
    HasSum (fun k => ‖FourierNeuralOperator.fourierCoeff v k i‖^2)
      ((((2*Real.pi)^d)⁻¹:ℝ) * ∫ x in torusBox d, (v x i)^2) := by
  let g := fun t : UnitAddTorus (Fin d) => (v (representative t) i : ℂ)
  have realMem : MemLp (fun x => v x i) 2 ((volume : Measure (UnitAddTorus (Fin d))).map representative) := by
    rw [map_representative]
    exact (hv i).smul_measure ENNReal.ofReal_ne_top
  have hg : MemLp g 2 volume := by
    exact Complex.ofRealCLM.comp_memLp' (realMem.comp_of_map representative_measurable.aemeasurable)
  let G := hg.toLp g
  have ae : G =ᵐ[volume] g := hg.coeFn_toLp
  have hc k : UnitAddTorus.mFourierCoeff G k = FourierNeuralOperator.fourierCoeff v k i := by
    rw [← coeff_transport]
    apply integral_congr_ae
    exact ae.mono (fun t ht => congrArg (fun z : ℂ => UnitAddTorus.mFourier (-k) t • z) ht)
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff G
  simp_rw [hc] at h
  convert h using 1
  symm
  calc
    _ = ∫ t, ‖g t‖^2 := integral_congr_ae (ae.mono fun t ht => by rw [ht])
    _ = _ := by
      have q := integral_transport (fun x => (((v x i)^2:ℝ):ℂ))
      have hr := congrArg Complex.re q
      rw [integral_complex_ofReal (f := fun t : UnitAddTorus (Fin d) => (v (representative t) i)^2),
        integral_complex_ofReal (μ := torusMeasure d) (f := fun x => (v x i)^2),← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re] at hr
      simpa [g,Real.norm_eq_abs,sq_abs] using hr
end AetherFourier
end

open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem _root_.solution {d : ℕ} {ιa ιu : Type} [Fintype ιa] [Fintype ιu]
    (σ : ℝ → ℝ) (hσ : IsActivation σ) (s s' : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (m : ℕ) (hm : s' < m) (hσm : ContDiff ℝ m σ) :
    UniversalApproxFNO σ d ιa ιu s 0 → UniversalApproxFNO σ d ιa ιu s s' := by
  exact assemble appendLayer (fun N => smoother N (regularity s' hs' m hm))
where
  partialJet {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ} (F : P × X → ℝ)
      (hF : ContDiff ℝ (r+1 : ℕ) F) (u : X) :
      ContDiff ℝ r (fun y : P × X => fderiv ℝ (fun x => F (y.1,x)) y.2 u) := by
    let f := fun (y : P × X) (x : X) => F (y.1,x)
    have hf : ContDiff ℝ (r+1 : ℕ) (Function.uncurry f) :=
      hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (hf.fderiv (f := f) contDiff_snd (by simp)).clm_apply contDiff_const
  continuousJet {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] (u : X) (l : ℕ)
      (F : P × X → ℝ) (hF : ContDiff ℝ l F) : Continuous (fun y : P × X =>
        (fun (f : X → ℝ) x => fderiv ℝ f x u)^[l] (fun x => F (y.1,x)) y.2) := by
    induction l generalizing F with
    | zero => exact hF.continuous
    | succ l ih =>
      exact ih _ (partialJet F hF u)
  halfSquare (z : ENNReal) : (z ^ ((1 : ℝ)/2))^2 = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  uniformZero {P X : Type} [UniformSpace P] [WeaklyLocallyCompactSpace P]
      [UniformSpace X] {B : Set X} (hB : IsCompact B) (g : P → B → ℝ)
      (hg : Continuous (Function.uncurry g)) (p : P) (hz : ∀ x, g p x = 0)
      (b : ℝ) (hb : 0 < b) : ∀ᶠ y in 𝓝 p, ∀ x, |g y x| ≤ b := by
    letI : CompactSpace B := isCompact_iff_compactSpace.1 hB
    filter_upwards [Metric.tendstoUniformly_iff.mp (Continuous.tendstoUniformly g hg p) b hb] with y hy
    intro x
    simpa only [hz,Real.dist_eq,zero_sub,abs_neg] using (hy x).le
  charSmooth {p : ℕ} (k : Fin p → ℤ) : ContDiff ℝ ⊤ (fourierChar k) := by
    have hp : ContDiff ℝ ⊤ (pairing k) :=
      ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hp).mul contDiff_const)
  coeffInt {d : ℕ} {ι : Type} (v : TorusFun d ι) (hv : MemL2 v) (k : Fin d → ℤ) (i : ι) :
      Integrable (fun x => (v x i : ℂ) * fourierChar (-k) x) (torusMeasure d) := by
    letI : IsFiniteMeasure (torusMeasure d) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact ((hv i).integrable (by norm_num)).ofReal.mul_bdd (charSmooth (-k)).continuous.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun x => by simp only [fourierChar, Complex.norm_exp_ofReal_mul_I, Std.le_refl])
  coeffSub {d : ℕ} {ι : Type} (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) (k : Fin d → ℤ) (i : ι) :
      fourierCoeff (v-w) k i = fourierCoeff v k i - fourierCoeff w k i := by
    simp only [fourierCoeff,Pi.sub_apply,Complex.ofReal_sub,sub_mul]
    rw [integral_sub (coeffInt v hv k i) (coeffInt w hw k i),mul_sub]
  smoother (N : ℕ) {ι : Type} [Fintype ι]
      (reg : let T := 2 * Real.pi
      let D := fun (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) => fderiv ℝ f x (Pi.single j 1)
      let U := (d : ℝ)^((m : ℝ)-1)
      let V := T^d/2
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) → MemSobolev s' v) ∧
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) →
        ∀ b : ℝ, 0 ≤ b → (∀ i x, x ∈ torusBox d → |v x i| ≤ b) →
        (∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) →
        sobolevNorm s' v ≤ (ENNReal.ofReal (V*(Fintype.card ι:ℝ)*(2+U*d)*b^2))^((1:ℝ)/2))) (K : Set (TorusFun d ι))
      (hK : IsSobolevCompact 0 K) (ε : ℝ) (hε : 0 < ε) :
      ∃ α β γ : ℝ, let F := fun (v : TorusFun d ι) x i =>
          (σ (α + β * fourierProj N v x i) - σ α)/γ
        ; SobolevContinuous 0 s' F ∧ ∀ v ∈ K, sobolevNorm s' (fourierProj N v - F v) ≤ ENNReal.ofReal ε := by
    clear * - d ι σ hσ s' hs' N m hm hσm reg K hK ε hε
    classical
    have coeffBound (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
        ENNReal.ofReal ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^(0:ℝ))) *
          (‖fourierCoeff v k i‖₊ : ENNReal)^2 ≤ (sobolevNorm 0 v)^2 := by
      unfold sobolevNorm
      rw [halfSquare]
      apply le_trans _ (ENNReal.le_tsum k)
      exact mul_le_mul' (le_refl _) (Finset.single_le_sum (f := fun j =>
        (‖fourierCoeff v k j‖₊ : ENNReal)^2) (fun j _ => bot_le) (Finset.mem_univ i))
    let T : ℝ := 2*Real.pi
    have hT : 0 < T := Real.two_pi_pos
    let C := ↥(freqBox d N) → ι → ℂ
    let c : TorusFun d ι → C := fun v k i => fourierCoeff v k.val i
    have coeffLim (v : ℕ → TorusFun d ι) (w : TorusFun d ι) (hv : ∀ n, MemL2 (v n))
        (hw : MemL2 w) (hlim : Tendsto (fun n => sobolevNorm 0 (v n - w)) atTop (𝓝 0)) :
        Tendsto (fun n => c (v n)) atTop (𝓝 (c w)) := by
      apply tendsto_pi_nhds.2
      intro k
      apply tendsto_pi_nhds.2
      intro i
      apply Metric.tendsto_nhds.2
      intro δ hδ
      let W := T^d / 2 * (1 + (∑ j, (k.val j : ℝ)^2)^(0:ℝ))
      have hW : 0 < W := by dsimp [W]; positivity
      have H := hlim.eventually_lt_const (show (0 : ENNReal) < ENNReal.ofReal (Real.sqrt W * δ)
        from ENNReal.ofReal_pos.mpr (mul_pos (Real.sqrt_pos.2 hW) hδ))
      filter_upwards [H] with n hn
      rw [dist_eq_norm]
      change ‖fourierCoeff (v n) k.val i - fourierCoeff w k.val i‖ < δ
      rw [← coeffSub _ _ (hv n) hw]
      let z := fourierCoeff (v n - w) k.val i
      change ‖z‖ < δ
      have hh := (coeffBound (v n-w) k.val i).trans_lt (show _ ^ (2:ℕ) < ENNReal.ofReal (Real.sqrt W * δ)^2 by
        simpa only [ENNReal.rpow_natCast] using ENNReal.rpow_lt_rpow hn (show 0 < ((2:ℕ):ℝ) by norm_num))
      change ENNReal.ofReal W * (‖z‖₊ : ENNReal)^2 < _ at hh
      rw [show (‖z‖₊ : ENNReal) = ENNReal.ofReal ‖z‖ from (ofReal_norm z).symm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hW.le,
        ← ENNReal.ofReal_pow (mul_pos (Real.sqrt_pos.2 hW) hδ).le] at hh
      have h := ENNReal.ofReal_lt_ofReal_iff'.mp hh
      rw [mul_pow, Real.sq_sqrt hW.le] at h
      have hs := lt_of_mul_lt_mul_left h.1 hW.le
      nlinarith only [hs,norm_nonneg z,hδ]
    have compactCoeffs : IsCompact (c '' K) := by
      apply isCompact_iff_isSeqCompact.2
      intro u hu
      choose v hv hc using hu
      obtain ⟨w,hw,φ,hφ,hlim⟩ := hK.2 v hv
      refine ⟨c w,⟨w,hw,rfl⟩,φ,hφ,?_⟩
      change Tendsto (fun n => u (φ n)) _ _
      simpa only [hc] using
        coeffLim (fun n => v (φ n)) w (fun n => (hK.1 _ (hv _)).1) (hK.1 _ hw).1 hlim
    let poly (z : C) (x : Fin d → ℝ) (i : ι) :=
      (∑ k : ↥(freqBox d N), z k i * fourierChar k.val x).re
    have poly_eq (v : TorusFun d ι) (x i) : poly (c v) x i = fourierProj N v x i := by
      unfold poly c fourierProj
      exact congrArg Complex.re (Finset.sum_coe_sort (freqBox d N) (fun k => fourierCoeff v k i * fourierChar k x))
    have polySmooth (i : ι) : ContDiff ℝ ⊤ (fun y : C × (Fin d → ℝ) => poly y.1 y.2 i) := by
      apply Complex.reCLM.contDiff.comp
      exact ContDiff.sum fun k _ => ((contDiff_apply_apply ℝ ℂ k i).comp contDiff_fst).mul
        ((charSmooth k.val).comp contDiff_snd)
    exact parameterSmoother N reg K ε hε c poly poly_eq polySmooth coeffLim compactCoeffs
  parameterSmoother {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [WeaklyLocallyCompactSpace C] (N : ℕ) {ι : Type} [Fintype ι]
      (reg : let T := 2 * Real.pi
      let D := fun (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) => fderiv ℝ f x (Pi.single j 1)
      let U := (d : ℝ)^((m : ℝ)-1)
      let V := T^d/2
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) → MemSobolev s' v) ∧
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) →
        ∀ b : ℝ, 0 ≤ b → (∀ i x, x ∈ torusBox d → |v x i| ≤ b) →
        (∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) →
        sobolevNorm s' v ≤ (ENNReal.ofReal (V*(Fintype.card ι:ℝ)*(2+U*d)*b^2))^((1:ℝ)/2))) (K : Set (TorusFun d ι))
      (ε : ℝ) (hε : 0 < ε)
      (c : TorusFun d ι → C) (poly : C → TorusFun d ι)
      (poly_eq : ∀ v x i, poly (c v) x i = fourierProj N v x i)
      (polySmooth : ∀ i, ContDiff ℝ ⊤ (fun y : C × (Fin d → ℝ) => poly y.1 y.2 i))
      (coeffLim : ∀ (v : ℕ → TorusFun d ι) (w : TorusFun d ι), (∀ n, MemL2 (v n)) →
        MemL2 w → Tendsto (fun n => sobolevNorm 0 (v n-w)) atTop (𝓝 0) →
        Tendsto (fun n => c (v n)) atTop (𝓝 (c w)))
      (compactCoeffs : IsCompact (c '' K)) :
      ∃ α β γ : ℝ, let F := fun (v : TorusFun d ι) x i =>
          (σ (α + β * fourierProj N v x i) - σ α)/γ
        ; SobolevContinuous 0 s' F ∧ ∀ v ∈ K, sobolevNorm s' (fourierProj N v - F v) ≤ ENNReal.ofReal ε := by
    classical
    have hd : ∃ x, deriv σ x ≠ 0 := by
      by_contra! hz
      have hdiff : Differentiable ℝ σ := hσ.2.2.differentiable (by norm_num)
      exact hσ.1 ⟨Polynomial.C (σ 0), fun x => by
        simpa only [Polynomial.eval_C] using is_const_of_deriv_eq_zero hdiff hz x 0⟩
    obtain ⟨a,ha⟩ := hd
    have projSmooth (v : TorusFun d ι) (i : ι) :
        ContDiff ℝ m (fun x => fourierProj N v x i) := by
      apply Complex.reCLM.contDiff.comp
      exact ContDiff.sum fun k _ => contDiff_const.mul ((charSmooth k).of_le le_top)
    have outputSmooth (h : ℝ) (v : TorusFun d ι) (i : ι) :
        ContDiff ℝ m (fun x => (σ (a + h * fourierProj N v x i) - σ a) /
          (h * deriv σ a)) := by
      exact ((hσm.comp (contDiff_const.add (contDiff_const.mul (projSmooth v i)))).sub
        contDiff_const).div_const _
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := Real.two_pi_pos
    let D {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :=
      fderiv ℝ f x (Pi.single j 1)
    let U := (d : ℝ)^((m : ℝ)-1)
    let V := T^d / 2
    have hu : 0 ≤ U := by dsimp [U]; positivity
    have hv0 : 0 ≤ V := by dsimp [V]; positivity
    obtain ⟨smoothMem,energyBound⟩ := reg
    have projPeriodic (j : Fin d) (x : Fin d → ℝ) (v : TorusFun d ι) (i : ι) :
        fourierProj N v (x + Pi.single j T) i = fourierProj N v x i := by
      have H (k : Fin d → ℤ) : fourierChar k (x + Pi.single j T) = fourierChar k x := by
        unfold fourierChar pairing
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add,
          add_mul, Complex.exp_add]
        have hs : (∑ l, (k l : ℝ) * (Pi.single j T : Fin d → ℝ) l) = k j * T := by
          simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hs]
        have h : (((k j : ℝ) * T : ℝ) : ℂ) * Complex.I = k j * (2 * Real.pi * Complex.I) := by
          dsimp [T]; push_cast; ring
        rw [h,Complex.exp_int_mul_two_pi_mul_I,mul_one]
      unfold fourierProj
      simp_rw [H]
    have outputMem (h : ℝ) (v : TorusFun d ι) : MemSobolev s' (fun x i =>
        (σ (a + h * fourierProj N v x i) - σ a) / (h * deriv σ a)) :=
      smoothMem _ (outputSmooth h v) (fun i j x => by rw [projPeriodic])
    let err (h : ℝ) (z : C) (x : Fin d → ℝ) (i : ι) :=
      poly z x i - (σ (a + h * poly z x i) - σ a) / (h * deriv σ a)
    have gradError (h : ℝ) (hh : h ≠ 0) (z : C) (x u : Fin d → ℝ) (i : ι) :
        fderiv ℝ (fun y => err h z y i) x u =
          (1 - deriv σ (a+h*poly z x i) / deriv σ a) * fderiv ℝ (fun y => poly z y i) x u := by
      let f := fun y => poly z y i
      have hf : DifferentiableAt ℝ f x :=
        ((polySmooth i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp only [ne_eq, WithTop.top_ne_zero, not_false_eq_true]) x
      have hσ' := ((hσ.2.2.differentiable (by norm_num)) (a + h * f x)).hasDerivAt
      have hinner := ((hf.hasFDerivAt.const_mul h).const_add a)
      have hout := ((hσ'.comp_hasFDerivAt x hinner).sub_const (σ a)).mul_const (h * deriv σ a)⁻¹
      have hd := (hf.hasFDerivAt.sub hout).fderiv
      simp only [err,div_eq_mul_inv]
      apply (congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L u) hd).trans
      simp only [mul_inv_rev, sub_apply, smul_apply, smul_eq_mul, f]
      field_simp [hh,ha] <;> ring
    let X := Fin d → ℝ
    let Y := (ℝ × C) × X
    have jetsZero (j : Fin d) (l : ℕ) : (D j)^[l] (fun _ : X => (0:ℝ)) = fun _ => 0 := by
      induction l with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply']; simp only [ih, fderiv_fun_const, Pi.zero_apply, zero_apply, D]
    have derivFamily (j : Fin d) (i : ι) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h ≠ 0, ∀ z x, G ((h,z),x) = (D j)^[m] (fun y => err h z y i) x := by
      obtain ⟨r,hr⟩ : ∃ r, m = r+1 := by
        cases m with
        | zero => norm_num at hm; linarith
        | succ n => exact ⟨n,rfl⟩
      let F (y : Y) := (1 - deriv σ (a + y.1.1 * poly y.1.2 y.2 i) / deriv σ a) *
        D j (fun x => poly y.1.2 x i) y.2
      have P : ContDiff ℝ (r+1 : ℕ) (fun y : Y => poly y.1.2 y.2 i) :=
        ((polySmooth i).of_le le_top).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
      have S : ContDiff ℝ r (deriv σ) := (contDiff_succ_iff_deriv.mp (by simpa only [hr, Nat.cast_add, Nat.cast_one] using hσm : ContDiff ℝ (↑r+1) σ)).2.2
      have hF : ContDiff ℝ r F := by
        apply ContDiff.mul _ (partialJet _ P (Pi.single j 1))
        apply contDiff_const.sub
        apply ContDiff.div_const
        exact S.comp (contDiff_const.add ((contDiff_fst.comp contDiff_fst).mul (P.of_le (by simp only [Nat.cast_add, Nat.cast_one, self_le_add_right]))))
      let G := fun y : Y => (D j)^[r] (fun x => F (y.1,x)) y.2
      refine ⟨G,continuousJet (Pi.single j 1) r F hF,?_,fun h hh z x => ?_⟩
      · intro z x
        simp only [G,F,zero_mul,add_zero,div_self ha,sub_self]
        exact congrFun (jetsZero j r) x
      change (D j)^[r] (fun x => F ((h,z),x)) x = _
      rw [hr,Function.iterate_succ_apply]
      apply congrArg (fun f => (D j)^[r] f x)
      funext y
      exact (gradError h hh z y (Pi.single j 1) i).symm
    have zeroFamily (i : ι) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h ≠ 0, ∀ z x, G ((h,z),x) = err h z x i := by
      let F (y : Y) := poly y.1.2 y.2 i * (1 - dslope σ a (a + y.1.1 * poly y.1.2 y.2 i) / deriv σ a)
      have hc : Continuous (dslope σ a) := by
        apply continuous_iff_continuousAt.2
        intro x
        rcases eq_or_ne x a with rfl | hn
        · exact continuousAt_dslope_same.2 (hσ.2.2.differentiable (by norm_num) _)
        · exact (continuousAt_dslope_of_ne hn).2 hσ.2.2.continuous.continuousAt
      have P : Continuous (fun y : Y => poly y.1.2 y.2 i) :=
        (polySmooth i).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      refine ⟨F, P.mul (continuous_const.sub ((hc.comp (continuous_const.add
        ((continuous_fst.comp continuous_fst).mul P))).div_const _)),by simp only [zero_mul, add_zero, dslope_same, ne_eq, ha, not_false_eq_true, div_self, sub_self, mul_zero,
    implies_true, F],?_⟩
      intro h hh z x
      have H := sub_smul_dslope σ a (a + h * poly z x i)
      simp only [add_sub_cancel_left, smul_eq_mul] at H
      dsimp [err,F]
      field_simp [hh,ha]
      rw [mul_comm h (poly z x i)] at H
      linarith only [H]
    let L := V * (Fintype.card ι : ℝ) * (2 + U*d)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    let b := ε / (Real.sqrt L + 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have hsmall : (ENNReal.ofReal (L*b^2))^((1 : ℝ)/2) ≤ ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow,Real.sqrt_mul hL,Real.sqrt_sq hb.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp [b]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hε]
    have uniform (G : Y → ℝ) (hG : Continuous G) (hzero : ∀ z x, G ((0,z),x) = 0) :
        ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ c '' K, ∀ x ∈ torusBox d, |G ((h,z),x)| ≤ b := by
      let B := (c '' K) ×ˢ torusBox d
      have hB : IsCompact B := compactCoeffs.prod isCompact_Icc
      let F := fun (h : ℝ) (y : B) => G ((h,y.val.1),y.val.2)
      have hf : Continuous (Function.uncurry F) := by
        apply hG.comp
        exact (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp
          continuous_snd))).prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      filter_upwards [uniformZero hB F hf 0 (fun y => hzero _ _) b hb] with h hh
      exact fun z hz x hx => hh ⟨(z,x),hz,hx⟩
    choose G hG hz hg using zeroFamily
    choose J hJ hj0 hj using derivFamily
    have Ez := Filter.eventually_all.2 (fun i => uniform (G i) (hG i) (hz i))
    have Ej := Filter.eventually_all.2 (fun j => Filter.eventually_all.2
      (fun i => uniform (J j i) (hJ j i) (hj0 j i)))
    have posE : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,h0,hj'⟩ := (Filter.Eventually.and posE
      ((Ez.and Ej).filter_mono nhdsWithin_le_nhds)).exists
    let A := fun (v : TorusFun d ι) x i =>
      (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a)
    have hev (v x i) : A v x i =
        (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a) := rfl
    have hcA : SobolevContinuous 0 s' A := by
      refine ⟨fun v _ => outputMem h v, ?_⟩
      intro w hw r hr
      by_contra! bad
      choose v hv hdist hbad using fun n : ℕ => bad (1/((n:ℝ)+1)) (by positivity)
      have hlim : Tendsto (fun n => sobolevNorm 0 (v n-w)) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (show Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) by
            simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (fun _ => bot_le) (fun n => (hdist n).le)
      have hc := coeffLim v w (fun n => (hv n).1) hw.1 hlim
      let η := r / (2*(Real.sqrt L + 1))
      have hη : 0 < η := by dsimp [η]; positivity
      have hsize : (ENNReal.ofReal (L*η^2))^((1:ℝ)/2) < ENNReal.ofReal r := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul hL, Real.sqrt_sq hη.le]
        apply (ENNReal.ofReal_lt_ofReal_iff hr).2
        dsimp [η]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith only [hr, mul_nonneg hr.le (Real.sqrt_nonneg L)]
      let φ (u : ℝ) := (σ (a+h*u)-σ a)/(h*deriv σ a)
      have hφ : ContDiff ℝ m φ := ((hσm.comp (contDiff_const.add
        (contDiff_const.mul contDiff_id))).sub contDiff_const).div_const _
      let P (i : ι) (y : C × X) := poly y.1 y.2 i
      let g : Y → C × X := fun y => (y.1.2,y.2)
      let g₀ : Y → C × X := fun y => (c w,y.2)
      have hg : ContDiff ℝ m g := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
      have hg₀ : ContDiff ℝ m g₀ := contDiff_const.prodMk contDiff_snd
      let F (i : ι) := ((φ ∘ P i) ∘ g) - ((φ ∘ P i) ∘ g₀)
      have Fs (i : ι) : ContDiff ℝ m (F i) := by
        have S : ContDiff ℝ m (P i) := (polySmooth i).of_le le_top
        have hS : ContDiff ℝ m (φ ∘ P i) := hφ.comp S
        exact (hS.comp (f := g) hg).sub (hS.comp (f := g₀) hg₀)
      have uniformAt (f : C × X → ℝ) (hf : Continuous f) (hf0 : ∀ x, f (c w,x) = 0) :
          ∀ᶠ n in atTop, ∀ x ∈ torusBox d, |f (c (v n),x)| ≤ η := by
        let B := torusBox d
        let g := fun (z : C) (x : B) => f (z,x.val)
        have hg : Continuous (Function.uncurry g) :=
          hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        filter_upwards [hc.eventually (uniformZero (B := B) isCompact_Icc g hg (c w)
          (fun x => hf0 _) η hη)] with n hn
        exact fun x hx => hn ⟨x,hx⟩
      have valBound (i : ι) := uniformAt (fun y => F i ((0,y.1),y.2))
        ((Fs i).continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
        (fun x => by simp only [Pi.sub_apply, Function.comp_apply, sub_self, F, g, g₀])
      let inc : C × X → Y := fun y => ((0,y.1),y.2)
      have hinc : Continuous inc :=
        (continuous_const.prodMk continuous_fst).prodMk continuous_snd
      have derBound (i : ι) (j : Fin d) := uniformAt
        (fun y => (D j)^[m] (fun x => F i ((0,y.1),x)) y.2)
        (show Continuous ((fun y : Y => (D j)^[m] (fun x => F i (y.1,x)) y.2) ∘ inc) from
          (continuousJet (Pi.single j 1) m (F i) (Fs i)).comp hinc)
        (fun x => by
          simp only [F,Pi.sub_apply,Function.comp_apply,g,g₀,sub_self]
          exact congrFun (jetsZero j m) x)
      obtain ⟨n,hn,hj⟩ := ((Filter.eventually_all.2 valBound).and
        (Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (derBound i)))).exists
      let e := A (v n) - A w
      have he (x i) : e x i = F i ((0,c (v n)),x) := by
        simp only [e,Pi.sub_apply,F,Function.comp_apply,g,g₀,P,φ,hev,poly_eq]
      apply (hbad n).not_gt
      apply lt_of_le_of_lt (energyBound e _ _ η hη.le _ _) hsize
      · intro i
        simpa only [e,Pi.sub_apply,hev] using (outputSmooth h (v n) i).sub (outputSmooth h w i)
      · intro i j x
        simp only [e,Pi.sub_apply,hev]
        rw [projPeriodic j x (v n) i,projPeriodic j x w i]
      · intro i x hx
        rw [he]
        exact hn i x hx
      · intro i j x hx
        simp only [he]
        exact hj i j x hx
    refine ⟨a,h,h*deriv σ a,hcA,fun v hv => ?_⟩
    let e : TorusFun d ι := fun x i => err h (c v) x i
    have he (x i) : e x i = fourierProj N v x i -
        (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a) := by simp only [poly_eq, e, err]
    have hefun : fourierProj N v - A v = e := by
      funext x i; rw [he,Pi.sub_apply,Pi.sub_apply,hev]
    rw [hefun]
    refine (energyBound e (fun i => ?_) (fun i j x => ?_) b hb.le (fun i x hx => ?_)
      (fun i j x hx => ?_)).trans hsmall
    · simpa only [show (fun x => e x i) = _ from funext (fun x => he x i)] using
        (projSmooth v i).sub (outputSmooth h v i)
    · simp only [he]
      rw [projPeriodic j x v i]
    · simpa only [hg i h hh.ne' (c v) x, e] using h0 i (c v) ⟨v,hv,rfl⟩ x hx
    · simpa only [hj j i h hh.ne' (c v) x, e] using hj' j i (c v) ⟨v,hv,rfl⟩ x hx
  compactProjection {d : ℕ} {ι : Type} [Fintype ι] (t : ℝ) (C : Set (TorusFun d ι))
        (hC : IsSobolevCompact t C) (r : ℝ) (hr : 0 < r) :
        (∀ N (v : TorusFun d ι), MemL2 (fourierProj N v)) ∧
        (∀ N, ∃ L : ℝ, 0 < L ∧ ∀ (v w : TorusFun d ι), MemL2 v → MemL2 w →
          sobolevNorm t (fourierProj N v - fourierProj N w) ≤ ENNReal.ofReal L * sobolevNorm 0 (v-w)) ∧
        (∀ v w : TorusFun d ι, MemL2 v → MemL2 w →
          sobolevNorm t v ^ 2 ≤ 2 * sobolevNorm t (v-w)^2 + 2 * sobolevNorm t w^2) ∧
        (∃ N₀, ∀ N ≥ N₀, ∀ v ∈ C, sobolevNorm t (v - fourierProj N v) < ENNReal.ofReal r) := by
    classical
    have exhaustive : Tendsto (freqBox d) atTop atTop := by
      apply tendsto_atTop.2
      intro S
      let M := ∑ k ∈ S, ∑ j, (k j).natAbs
      filter_upwards [eventually_ge_atTop M] with N hN
      intro k hk
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have h1 := Finset.single_le_sum (f := fun i => (k i).natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun q : Fin d → ℤ => ∑ i, (q i).natAbs)
        (fun q _ => Nat.zero_le _) hk
      have hj := h1.trans (h2.trans hN)
      omega
    let energy (v : TorusFun d ι) (k : Fin d → ℤ) :=
      ENNReal.ofReal ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^t)) *
        ∑ i, (‖fourierCoeff v k i‖₊ : ENNReal)^2
    have tail (v : TorusFun d ι) (hv : MemSobolev t v) :
        Tendsto (fun N : ℕ => ∑' k : {k // k ∉ freqBox d N}, energy v k) atTop (𝓝 0) := by
      apply (ENNReal.tendsto_tsum_compl_atTop_zero _).comp exhaustive
      intro htop
      have hh := hv.2
      change (∑' k, energy v k) ^ ((1 : ℝ)/2) < ⊤ at hh
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hh
      exact lt_irrefl _ hh
    let remEnergy (N : ℕ) (v : TorusFun d ι) :=
      ∑' k : {k // k ∉ freqBox d N}, energy v k
    have splitEnergy (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) (k) :
        energy v k ≤ 2 * energy (v-w) k + 2 * energy w k := by
      dsimp only [energy]
      rw [show ∀ a b c : ENNReal, 2*(a*b)+2*(a*c) = a*(2*b+2*c) by intros; ring]
      apply mul_le_mul_right
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [coeffSub v w hv hw]
      exact_mod_cast (show ‖fourierCoeff v k i‖ ^ 2 ≤
        2 * ‖fourierCoeff v k i - fourierCoeff w k i‖ ^ 2 + 2 * ‖fourierCoeff w k i‖ ^ 2 by
          have h := norm_add_le (fourierCoeff v k i - fourierCoeff w k i) (fourierCoeff w k i)
          rw [sub_add_cancel] at h
          have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
          nlinarith only [hh,sq_nonneg (‖fourierCoeff v k i - fourierCoeff w k i‖ - ‖fourierCoeff w k i‖)])
    have hsquare (v : TorusFun d ι) : sobolevNorm t v ^ 2 = ∑' k, energy v k := by
      exact halfSquare _
    have split (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) :
        sobolevNorm t v ^ 2 ≤ 2 * sobolevNorm t (v-w)^2 + 2 * sobolevNorm t w^2 := by
      simp only [hsquare, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum (splitEnergy v w hv hw)
    have uniformTail (e : ENNReal) (he : 0 < e) :
        ∃ N₀, ∀ N ≥ N₀, ∀ v ∈ C, remEnergy N v < e := by
      by_contra! h
      choose M hM u hu hbad using h
      have hMlim : Tendsto M atTop atTop := tendsto_atTop_mono hM tendsto_id
      obtain ⟨w, hw, φ, hφ, hlim⟩ := hC.2 u hu
      have hwt := (tail w (hC.1 w hw)).comp (hMlim.comp hφ.tendsto_atTop)
      have hsq := ENNReal.Tendsto.pow (n := 2) hlim
      simp only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), hsquare] at hsq
      have hboth := (ENNReal.Tendsto.const_mul (a := 2) hsq (by simp only [ne_eq, not_true_eq_false, ENNReal.ofNat_ne_top, not_false_eq_true, or_true])).add
        (ENNReal.Tendsto.const_mul (a := 2) hwt (by simp only [ne_eq, not_true_eq_false, ENNReal.ofNat_ne_top, not_false_eq_true, or_true]))
      have hsmall : ∀ᶠ n in atTop, 2 * (∑' k, energy (u (φ n) - w) k) +
          2 * remEnergy (M (φ n)) w < e := by
        apply (show Tendsto _ _ (𝓝 (0 : ENNReal)) from by simpa only [Function.comp_apply, mul_zero, add_zero] using hboth).eventually (gt_mem_nhds he)
      obtain ⟨n, hn⟩ := hsmall.exists
      apply (not_lt_of_ge (hbad (φ n)))
      refine lt_of_le_of_lt ?_ hn
      calc
        _ ≤ ∑' k : {k // k ∉ freqBox d (M (φ n))}, (2 * energy (u (φ n)-w) k + 2 * energy w k) :=
          ENNReal.tsum_le_tsum fun k => splitEnergy _ _ (hC.1 _ (hu _)).1 (hC.1 _ hw).1 k
        _ ≤ _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          exact add_le_add (mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
            (Subtype.val_injective : Function.Injective (Subtype.val : {k // k ∉ freqBox d (M (φ n))} → _))
            (energy (u (φ n) - w))) 2) le_rfl
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := Real.two_pi_pos
    have ortho (k l : Fin d → ℤ) : (((T^d)⁻¹ : ℝ) : ℂ) *
        (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
          if k = l then 1 else 0 := by
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
      have liftChar (j : Fin d → ℤ) (t : UnitAddTorus (Fin d)) :
          fourierChar j (AetherFourier.representative t) = UnitAddTorus.mFourier j t := by
        let x := (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val
        have hx : (fun i => (x i : UnitAddCircle)) = t :=
          (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
        exact (AetherFourier.char_scale j x).symm.trans (congrArg (UnitAddTorus.mFourier j) hx)
      rw [← AetherFourier.integral_transport (fun x => fourierChar k x * fourierChar (-l) x)]
      simp_rw [liftChar,UnitAddTorus.mFourier_neg]
      have H := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) l k
      rw [ContinuousMap.inner_toLp] at H
      simpa only [show (l = k) ↔ k = l from eq_comm] using H
    have charCont (k : Fin d → ℤ) : Continuous (fourierChar k) := (charSmooth _).continuous
    have negChar (k : Fin d → ℤ) (x) :
        starRingEnd ℂ (fourierChar k x) = fourierChar (-k) x := by
      unfold fourierChar pairing
      rw [← Complex.exp_conj]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, map_mul, map_sum, map_intCast,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_neg]
    have negCoeff {ι : Type} (v : TorusFun d ι) (k) (i) :
        starRingEnd ℂ (fourierCoeff v k i) = fourierCoeff v (-k) i := by
      unfold fourierCoeff
      rw [map_mul, ← integral_conj]
      simp only [Complex.conj_ofReal, map_mul, negChar]
    have negBox (N : ℕ) (k : Fin d → ℤ) : -k ∈ freqBox d N ↔ k ∈ freqBox d N := by
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
      constructor <;> intro h j <;> specialize h j <;> omega
    have projExpansion {ι : Type} (v : TorusFun d ι) (N) (x) (i) :
        (fourierProj N v x i : ℂ) = ∑ k ∈ freqBox d N, fourierCoeff v k i * fourierChar k x := by
      let z := ∑ k ∈ freqBox d N, fourierCoeff v k i * fourierChar k x
      have hz : starRingEnd ℂ z = z := by
        dsimp only [z]
        simp only [map_sum, map_mul, negCoeff, negChar]
        exact Finset.sum_nbij' (fun k => -k) (fun k => -k)
          (fun k hk => (negBox N k).2 hk) (fun k hk => (negBox N k).2 hk)
          (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)
      obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hz
      change (z.re : ℂ) = z
      simp only [hr, Complex.ofReal_re]
    have projCoeff {ι : Type} (v : TorusFun d ι) (N) (l) (i) :
        fourierCoeff (fourierProj N v) l i =
          if l ∈ freqBox d N then fourierCoeff v l i else 0 := by
      unfold fourierCoeff at ⊢
      simp_rw [projExpansion, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
        rw [Finset.mul_sum]
        change (∑ k ∈ freqBox d N, (((T^d)⁻¹ : ℝ) : ℂ) * (fourierCoeff v k i * _)) = _
        simp_rw [mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (fourierCoeff v _ i), ortho]
        simp only [fourierCoeff, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      · intro k _
        exact ((continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc)
    have projL2 (N) (v : TorusFun d ι) : MemL2 (fourierProj N v) := by
      intro i
      have hc : Continuous (fun x => fourierProj N v x i) := by
        unfold fourierProj
        exact Complex.continuous_re.comp (continuous_finsetSum _ fun k _ =>
          continuous_const.mul (charCont k))
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    have projectionError (N) (v : TorusFun d ι) (hv : MemL2 v) :
        sobolevNorm t (v - fourierProj N v) ^ 2 = remEnergy N v := by
      rw [hsquare]
      change _ = ∑' k : {k // k ∈ {k | k ∉ freqBox d N}}, energy v k
      rw [tsum_subtype]
      apply tsum_congr
      intro k
      by_cases hk : k ∈ freqBox d N <;>
        simp [energy, coeffSub _ _ hv (projL2 N v), projCoeff, hk, Set.indicator]
    have uniformProjection (r : ℝ) (hr : 0 < r) : ∃ N₀, ∀ N ≥ N₀, ∀ v ∈ C,
        sobolevNorm t (v - fourierProj N v) < ENNReal.ofReal r := by
      obtain ⟨N, hN⟩ := uniformTail ((ENNReal.ofReal r)^2) (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hr) _)
      refine ⟨N, fun L hL a ha => ?_⟩
      apply lt_of_not_ge
      intro h
      have hh := pow_le_pow_left' h 2
      rw [projectionError L _ (hC.1 a ha).1] at hh
      exact (hN L hL _ ha).not_ge hh
    refine ⟨projL2, ?_, split, uniformProjection r hr⟩
    intro N
    let q (k : Fin d → ℤ) := (∑ j, (k j : ℝ)^2)^t
    have hq k : 0 ≤ q k := Real.rpow_nonneg (by positivity) _
    let M := 1 + ∑ k ∈ freqBox d N, q k
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨M^((1:ℝ)/2), Real.rpow_pos_of_pos hM _, fun v w hv hw => ?_⟩
    unfold sobolevNorm
    rw [← ENNReal.ofReal_rpow_of_nonneg hM.le (by norm_num : 0 ≤ (1:ℝ)/2),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.tsum_mul_left]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply ENNReal.tsum_le_tsum
    intro k
    simp only [coeffSub _ _ (projL2 N v) (projL2 N w),projCoeff,coeffSub v w hv hw,Real.rpow_zero]
    by_cases hk : k ∈ freqBox d N
    · simp only [if_pos hk, ← mul_assoc]
      apply mul_le_mul_left
      rw [← ENNReal.ofReal_mul hM.le]
      apply ENNReal.ofReal_le_ofReal
      have he : 1 + q k ≤ M := add_le_add_right
        (Finset.single_le_sum (f := q) (fun j _ => hq j) hk) 1
      have hf := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2*Real.pi)^d/2)
      change (2*Real.pi)^d/2 * (1+q k) ≤ _
      nlinarith only [hf,mul_nonneg (by positivity : 0 ≤ (2*Real.pi)^d/2) hM.le]
    · simp only [hk, ↓reduceIte, sub_self, nnnorm_zero, ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, zero_le]
  assemble (build : ∀ (net : FNO d ιa ιu) (N : ℕ) (α β γ : ℝ),
        ∃ B : FNO d ιa ιu, ∀ a, MemL2 a → ∀ x i, B.eval σ a x i =
          (σ (α + β * fourierProj N (net.eval σ a) x i)-σ α)/γ)
      (smoothOn : ∀ (N : ℕ) (K : Set (TorusFun d ιu)), IsSobolevCompact 0 K →
        ∀ ε : ℝ, 0 < ε → ∃ α β γ : ℝ,
        let F := fun (v : TorusFun d ιu) x i => (σ (α+β*fourierProj N v x i)-σ α)/γ
        SobolevContinuous 0 s' F ∧ ∀ v ∈ K, sobolevNorm s' (fourierProj N v - F v) ≤ ENNReal.ofReal ε) :
      UniversalApproxFNO σ d ιa ιu s 0 → UniversalApproxFNO σ d ιa ιu s s' := by
    classical
    intro base G hG K hK ε hε
    have imageCompact {t : ℝ} (G : TorusFun d ιa → TorusFun d ιu) (hG : SobolevContinuous s t G) :
        IsSobolevCompact t (G '' K) := by
      constructor
      · rintro _ ⟨a, ha, rfl⟩
        exact hG.1 a (hK.1 a ha)
      · intro v hv
        choose u hu huv using hv
        obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.2 u hu
        refine ⟨G a, ⟨a, ha, rfl⟩, φ, hφ, ENNReal.tendsto_nhds_zero.mpr ?_⟩
        intro e he
        obtain ⟨r, hr, hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
        have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
        obtain ⟨δ, hδ, hcont⟩ := hG.2 a (hK.1 a ha) r hr'
        filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n hn
        rw [← huv (φ n)]
        exact (hcont _ (hK.1 _ (hu _)) hn).le.trans (by simpa only [ENNReal.ofReal_coe_nnreal] using hre.le)
    have compare (v : TorusFun d ιu) :
        sobolevNorm 0 v ≤ (2 : ENNReal) ^ ((1 : ℝ) / 2) * sobolevNorm s' v := by
      unfold sobolevNorm
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.tsum_mul_left]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← mul_assoc]
      apply mul_le_mul_left
      have hpow : 0 ≤ (∑ j, (k j : ℝ)^2) ^ s' := Real.rpow_nonneg (by positivity) _
      have hvol : 0 ≤ (2 * Real.pi)^d / 2 := by positivity
      rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_zero]
      nlinarith only [mul_nonneg hvol hpow]
    have hfac : (2 : ENNReal) ^ ((1 : ℝ) / 2) ≤ 2 := by
      calc
        _ ≤ (2 : ENNReal) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := ENNReal.rpow_one _
    have cmp (v : TorusFun d ιu) : sobolevNorm 0 v ≤ 2 * sobolevNorm s' v :=
      (compare v).trans (mul_le_mul_left hfac _)
    have hG₀ : SobolevContinuous s 0 G := by
      constructor
      · intro a ha
        obtain ⟨hl, hn⟩ := hG.1 a ha
        exact ⟨hl, (cmp _).trans_lt (ENNReal.mul_lt_top (by norm_num) hn)⟩
      · intro a ha e he
        obtain ⟨δ, hp, hd⟩ := hG.2 a ha (e / 2) (by positivity)
        refine ⟨δ, hp, fun b hb hbδ => ?_⟩
        calc
          _ ≤ 2 * sobolevNorm s' (G b - G a) := cmp _
          _ < 2 * ENNReal.ofReal (e / 2) := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (hd b hb hbδ)
          _ = _ := by rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    obtain ⟨projMem, invBound, split, N, hN⟩ :=
      compactProjection s' (G '' K) (imageCompact G hG) (ε/4) (by positivity)
    obtain ⟨L,hL,smooth⟩ := invBound N
    obtain ⟨net,hnet,herr⟩ := base G hG₀ K hK (ε/4/L) (by positivity)
    have cancel (r : ℝ) (hr : 0 ≤ r) :
        ENNReal.ofReal L * ENNReal.ofReal (r/L) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_mul hL.le]
      congr 1
      field_simp
    have projectedError (a) (ha : a ∈ K) :
        sobolevNorm s' (fourierProj N (G a) - fourierProj N (net.eval σ a)) ≤ ENNReal.ofReal (ε/4) := by
      exact (smooth _ _ (hG.1 a (hK.1 a ha)).1 (hnet.1 a (hK.1 a ha)).1).trans
        ((mul_le_mul_right (herr a ha) _).trans_eq (cancel _ (by positivity)))
    let H := fun a => fourierProj N (net.eval σ a)
    have rawCompact := imageCompact (net.eval σ) hnet
    obtain ⟨α,β,γ,hAmem,hAerr⟩  := smoothOn N _ rawCompact (ε/4) (by positivity)
  
    let A := fun (v : TorusFun d ιu) x i => (σ (α + β * fourierProj N v x i)-σ α)/γ
    have combinedError (a) (ha : a ∈ K) :
        sobolevNorm s' (G a - A (net.eval σ a)) ≤ ENNReal.ofReal ε := by
      let u := G a
      let v := fourierProj N u
      let w := H a
      let z := A (net.eval σ a)
      have hu : MemL2 u := (hG.1 a (hK.1 a ha)).1
      have hv : MemL2 v := projMem N u
      have hw : MemL2 w := projMem N _
      have hz : MemL2 z := (hAmem.1 _ (hnet.1 a (hK.1 a ha))).1
      have subL2 (f g : TorusFun d ιu) (hf : MemL2 f) (hg : MemL2 g) :
          MemL2 (f-g) := fun i => (hf i).sub (hg i)
      have first := split (u-z) (v-z) (subL2 _ _ hu hz) (subL2 _ _ hv hz)
      have second := split (v-z) (w-z) (subL2 _ _ hv hz) (subL2 _ _ hw hz)
      rw [show u-z-(v-z) = u-v from sub_sub_sub_cancel_right ..] at first
      rw [show v-z-(w-z) = v-w from sub_sub_sub_cancel_right ..] at second
      let q := ENNReal.ofReal (ε/4)
      have e1 : sobolevNorm s' (u-v) ≤ q := (hN N le_rfl u ⟨a,ha,rfl⟩).le
      have e2 : sobolevNorm s' (v-w) ≤ q := projectedError a ha
      have e3 : sobolevNorm s' (w-z) ≤ q := hAerr _ ⟨a,ha,rfl⟩
      have es : sobolevNorm s' (v-z)^2 ≤ 2*q^2 + 2*q^2 := second.trans (add_le_add (mul_le_mul_right (pow_le_pow_left' e2 2) 2)
        (mul_le_mul_right (pow_le_pow_left' e3 2) 2))
      have ef : sobolevNorm s' (u-z)^2 ≤ 2*q^2 + 2*(2*q^2 + 2*q^2) := first.trans (add_le_add (mul_le_mul_right (pow_le_pow_left' e1 2) 2) (mul_le_mul_right es 2))
      change sobolevNorm s' (u-z) ≤ _
      by_contra! bad
      have low := ENNReal.rpow_lt_rpow bad (by norm_num : (0:ℝ) < (2:ℕ))
      simp only [ENNReal.rpow_natCast] at low
      apply (low.trans_le ef).not_ge
      rw [show 2*q^2 + 2*(2*q^2+2*q^2) = 10*q^2 by ring]
      dsimp only [q]
      rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_pow (by positivity : 0 ≤ ε/4)]
      rw [show (10:ENNReal) = ENNReal.ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [sq_nonneg ε]
  
    have compositeContinuous : SobolevContinuous s s' (fun a => A (net.eval σ a)) := by
      refine ⟨fun a ha => hAmem.1 _ (hnet.1 a ha), ?_⟩
      intro a ha r hr
      obtain ⟨e,he,hout⟩ := hAmem.2 _ (hnet.1 a ha) r hr
      obtain ⟨δ,hδ,hin⟩ := hnet.2 a ha e he
      exact ⟨δ,hδ,fun b hb hd => hout _ (hnet.1 b hb) (hin b hb hd)⟩
    obtain ⟨B,hB⟩ := build net N α β γ
    have eqv (a) (ha : MemSobolev s a) : B.eval σ a = A (net.eval σ a) :=
      funext fun x => funext fun i => hB a ha.1 x i
    refine ⟨B,⟨fun a ha => (eqv a ha) ▸ compositeContinuous.1 a ha, ?_⟩, ?_⟩
    · intro a ha z hz
      obtain ⟨δ,hδ,hc⟩ := compositeContinuous.2 a ha z hz
      exact ⟨δ,hδ,fun b hb hba => by rw [eqv a ha,eqv b hb]; exact hc b hb hba⟩
    · intro a ha
      rw [eqv a (hK.1 a ha)]
      exact combinedError a ha
  appendLayer (net : FNO d ιa ιu) (N : ℕ) (α β γ : ℝ) :
      ∃ B : FNO d ιa ιu, ∀ a, MemL2 a → ∀ x i, B.eval σ a x i =
        (σ (α + β * fourierProj N (net.eval σ a) x i) - σ α) / γ := by
    classical
    letI : IsFiniteMeasure (torusMeasure d) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    let n := Fintype.card ιu
    let e : ιu ≃ Fin n := Fintype.equivFin ιu
    let r := n+1
    let M := max net.modes N
    let crop {p : ℕ} (m : ℕ) (P : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) :=
      fun k => if k ∈ freqBox d m then P k else 0
    have cropEq {p : ℕ} (m : ℕ) (hm : m ≤ M) (P : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
        (v : TorusFun d (Fin p)) : fourierMultiplier M (crop m P) v = fourierMultiplier m P v := by
      have hsub : freqBox d m ⊆ freqBox d M := by
        intro k hk
        simp only [freqBox,Fintype.mem_piFinset,Finset.mem_Icc] at *
        intro j
        have := hk j
        omega
      funext x i
      unfold fourierMultiplier
      congr 1
      rw [← Finset.sum_subset hsub (f := fun k => ∑ j, crop m P k i j * fourierCoeff v k j * fourierChar k x)
        (fun k _ hk => by simp only [hk, ↓reduceIte, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, crop])]
      exact Finset.sum_congr rfl fun k hk => by simp only [hk, ↓reduceIte, crop]
    let pad {R : Type} [Zero R] (P : Matrix (Fin net.lift) (Fin net.lift) R) :
        Matrix (Fin (net.lift+r)) (Fin (net.lift+r)) R :=
      Fin.append (fun i => Fin.append (P i) 0) 0
    let mat (j : Fin r) : Fin net.lift → ℝ := Fin.cases 0 (fun l => net.Q (e.symm l)) j
    let lastP : (Fin d → ℤ) → Matrix (Fin (net.lift+r)) (Fin (net.lift+r)) ℂ :=
      fun _ => Fin.append 0 (fun j => Fin.append (fun t => (β : ℂ) * (mat j t : ℂ)) 0)
    let B : FNO d ιa ιu := {
      lift := net.lift+r, depth := net.depth+1, modes := M,
      R := Fin.append net.R 0,
      Q := fun i => Fin.append 0 (Fin.cases (-γ⁻¹) (fun l => if l = e i then γ⁻¹ else 0)),
      W := Fin.lastCases 0 (fun l => pad (net.W l)),
      P := Fin.lastCases (crop N lastP) (fun l k => pad (crop net.modes (net.P l) k)),
      b := Fin.lastCases (fun _ _ => α) (fun l x => Fin.append (net.b l x) 0),
      b_memL2 := by
        intro l
        refine Fin.lastCases ?_ (fun t => ?_) l
        · intro i
          simpa only [Fin.lastCases_last] using (memLp_const (μ := torusMeasure d) (p := 2) α)
        · intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa only [Fin.lastCases_castSucc, Fin.append_left] using net.b_memL2 t j
          · simpa using (MemLp.zero (ε := ℝ) (μ := torusMeasure d) (p := 2)) }
    let left (v : TorusFun d (Fin (net.lift+r))) : TorusFun d (Fin net.lift) :=
      fun x j => v x (Fin.castAdd r j)
    have cf (v : TorusFun d (Fin (net.lift+r))) (k) (j) :
        fourierCoeff v k (Fin.castAdd r j) = fourierCoeff (left v) k j := rfl
    have layerLeft (v : TorusFun d (Fin (net.lift+r))) (l : Fin net.depth) :
        left (B.layer σ l.castSucc v) = net.layer σ l (left v) := by
      funext x i
      have spec := congrFun (congrFun (cropEq net.modes (le_max_left _ _) (net.P l) (left v)) x) i
      have hW : B.W l.castSucc = pad (net.W l) := by
        dsimp only [B]
        rw [Fin.lastCases_castSucc]
      have hP : B.P l.castSucc = fun k => pad (crop net.modes (net.P l) k) := by
        dsimp only [B]
        rw [Fin.lastCases_castSucc]
      have hb : B.b l.castSucc = fun x => Fin.append (net.b l x) 0 := by
        dsimp only [B]
        rw [Fin.lastCases_castSucc]
      have prow {S : Type} [Zero S] (P : Matrix (Fin net.lift) (Fin net.lift) S) (i) :
          pad P (Fin.castAdd r i) = Fin.append (P i) 0 := Fin.append_left _ _ _
      have dotLeft {S : Type} [Semiring S] (g : Fin net.lift → S) (f : Fin (net.lift+r) → S) :
          (∑ j : Fin (net.lift+r), Fin.append g (0 : Fin r → S) j * f j) =
            ∑ j, g j * f (Fin.castAdd r j) := by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left,Fin.append_right,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
      have weight : (B.W l.castSucc).mulVec (v x) (Fin.castAdd r i) =
          (net.W l).mulVec (left v x) i := by
        rw [hW]
        change (∑ j, pad (net.W l) (Fin.castAdd r i) j * v x j) = _
        rw [prow,dotLeft]
        rfl
      have blockSpec : fourierMultiplier M (B.P l.castSucc) v x (Fin.castAdd r i) =
          fourierMultiplier M (crop net.modes (net.P l)) (left v) x i := by
        rw [hP]
        unfold fourierMultiplier
        apply congrArg Complex.re
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        apply congrArg (· * fourierChar k x)
        change (∑ t, pad (crop net.modes (net.P l) k) (Fin.castAdd r i) t * fourierCoeff v k t) = _
        rw [prow]
        exact dotLeft (crop net.modes (net.P l) k i) (fourierCoeff v k)
      change σ (_ + _ + _) = _
      simp only [left,FNO.layer] at ⊢
      have hbval : B.b l.castSucc x (Fin.castAdd r i) = net.b l x i := by
        rw [hb]
        exact Fin.append_left _ _ _
      rw [weight,blockSpec,spec,hbval]
    obtain ⟨Lip,hlip⟩ := hσ.2.1
    have act (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (torusMeasure d)) :
        MemLp (fun x => σ (f x)) 2 (torusMeasure d) := by
      have hc : LipschitzWith Lip (fun t => σ t - σ 0) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using hlip.dist_le_mul x y
      have h := (hc.comp_memLp (sub_self _) hf).add (memLp_const (μ := torusMeasure d) (p := 2) (σ 0))
      convert h using 1
      funext x
      exact (sub_add_cancel _ _).symm
    have matL2 {I J : Type} [Fintype I] (P : Matrix J I ℝ) (v : TorusFun d I) (hv : MemL2 v) :
        MemL2 (fun x => P.mulVec (v x)) := by
      intro i
      exact memLp_finsetSum _ (fun j _ => (hv j).const_mul (P i j))
    have stepL2 (v : TorusFun d (Fin net.lift)) (hv : MemL2 v) (l : Fin net.depth) :
        MemL2 (net.layer σ l v) := by
      intro i
      apply act
      apply ((matL2 _ _ hv i).add (net.b_memL2 l i)).add
      have hc : Continuous (fun x => fourierMultiplier net.modes (net.P l) v x i) := by
        apply Complex.continuous_re.comp
        exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul (charSmooth k).continuous
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    refine ⟨B,fun a ha => ?_⟩
    let u := (List.finRange net.depth).foldl (fun v l => net.layer σ l v) (fun x => net.R.mulVec (a x))
    let v := (List.finRange net.depth).foldl (fun v (l : Fin net.depth) => B.layer σ l.castSucc v)
      (fun x => B.R.mulVec (a x))
    have foldL2 (ls : List (Fin net.depth)) (w) (hw : MemL2 w) :
        MemL2 (ls.foldl (fun w l => net.layer σ l w) w) := by
      induction ls generalizing w with
      | nil => exact hw
      | cons l ls ih => exact ih _ (stepL2 w hw l)
    have hu : MemL2 u := foldL2 _ _ (matL2 _ a ha)
    have foldLeft (ls : List (Fin net.depth)) (w) :
        left (ls.foldl (fun w (l : Fin net.depth) => B.layer σ l.castSucc w) w) =
          ls.foldl (fun w l => net.layer σ l w) (left w) := by
      induction ls generalizing w with
      | nil => rfl
      | cons l ls ih => simp only [List.foldl_cons,ih,layerLeft]
    have hv : left v = u := by
      unfold v u
      rw [foldLeft]
      congr 1
      funext x j
      change (∑ i, B.R (Fin.castAdd r j) i * a x i) = _
      rw [show B.R (Fin.castAdd r j) = net.R j from Fin.append_left _ _ _]
      rfl
    have readout (x) (i) : net.eval σ a x i = net.Q.mulVec (u x) i := rfl
    have cfQ (k : Fin d → ℤ) (i : ιu) : fourierCoeff (net.eval σ a) k i =
        ∑ j, (net.Q i j : ℂ) * fourierCoeff u k j := by
      simp only [fourierCoeff,readout,Matrix.mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
        Finset.sum_mul,mul_assoc]
      rw [integral_finsetSum _ (fun j _ => (coeffInt u hu k j).const_mul (net.Q i j : ℂ))]
      simp only [integral_const_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have finSpec (x) (j : Fin r) : fourierMultiplier M (crop N lastP) v x (Fin.natAdd net.lift j) =
        (∑ k ∈ freqBox d N, ∑ t, ((β : ℂ)*(mat j t : ℂ))*fourierCoeff u k t * fourierChar k x).re := by
      rw [cropEq N (le_max_right _ _)]
      simp only [fourierMultiplier,lastP,Fin.append_right,Fin.sum_univ_add,Fin.append_left,
        cf,hv,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    let w := B.layer σ (Fin.last net.depth) v
    have lastEval (x) (j : Fin r) : w x (Fin.natAdd net.lift j) =
        σ (α + (∑ k ∈ freqBox d N, ∑ t, ((β : ℂ)*(mat j t : ℂ))*fourierCoeff u k t * fourierChar k x).re) := by
      change σ (_ + _ + _) = _
      simp only [B,Fin.lastCases_last,Matrix.zero_mulVec,Pi.zero_apply,zero_add,finSpec]
    have baseline (x) : w x (Fin.natAdd net.lift (0 : Fin r)) = σ α := by
      simp only [lastEval, Fin.cases_zero, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    Finset.sum_const_zero, Complex.zero_re, add_zero, mat]
    have channel (x) (i : ιu) : w x (Fin.natAdd net.lift (e i).succ) =
        σ (α + β * fourierProj N (net.eval σ a) x i) := by
      rw [lastEval]
      unfold fourierProj
      simp only [mat,Fin.cases_succ,Equiv.symm_apply_apply,cfQ,Finset.sum_mul]
      rw [← Complex.re_ofReal_mul]
      simp only [Finset.mul_sum,mul_assoc]
    intro x i
    have unfoldEval : B.eval σ a x i = B.Q.mulVec (w x) i := by
      change B.Q.mulVec (((List.finRange (net.depth+1)).foldl (fun v l => B.layer σ l v)
        (fun x => B.R.mulVec (a x))) x) i = _
      rw [List.finRange_succ_last,List.foldl_append,List.foldl_map]
      rfl
    rw [unfoldEval]
    change (∑ j, Fin.append (0 : Fin net.lift → ℝ) (Fin.cases (-γ⁻¹)
      (fun l : Fin n => if l = e i then γ⁻¹ else 0)) j * w x j) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,Fin.append_right]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,baseline,channel,div_eq_mul_inv]
    ring

  regularity {d : ℕ} {ι : Type} [Fintype ι] (s' : ℝ) (hs' : 0 ≤ s') (m : ℕ) (hm : s' < m) :
      let T := 2 * Real.pi
      let D := fun (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) => fderiv ℝ f x (Pi.single j 1)
      let U := (d : ℝ)^((m : ℝ)-1)
      let V := T^d/2
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) → MemSobolev s' v) ∧
      (∀ (v : TorusFun d ι), (∀ i, ContDiff ℝ m (fun x => v x i)) →
        (∀ i j x, v (x + Pi.single j T) i = v x i) →
        ∀ b : ℝ, 0 ≤ b → (∀ i x, x ∈ torusBox d → |v x i| ≤ b) →
        (∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) →
        sobolevNorm s' v ≤ (ENNReal.ofReal (V*(Fintype.card ι:ℝ)*(2+U*d)*b^2))^((1:ℝ)/2)) := by
    classical
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := Real.two_pi_pos
    have periodicIntegral {p : ℕ} (j : Fin (p+1))
        (f : (Fin (p+1) → ℝ) → ℂ) (hf : ContDiff ℝ 1 f)
        (hface : ∀ y, f (j.insertNth T y) = f (j.insertNth 0 y)) :
        (∫ x in torusBox (p+1), fderiv ℝ f x (Pi.single j 1)) = 0 := by
      let F (i : Fin (p+1)) := if i = j then f else fun _ => (0 : ℂ)
      let D (i : Fin (p+1)) (x : Fin (p+1) → ℝ) :=
        if i = j then fderiv ℝ f x else 0
      have hc (i) : Continuous (F i) := by
        by_cases hi : i = j
        · simpa only [F, if_pos hi] using hf.continuous
        · simpa only [F, if_neg hi] using (continuous_const (y := (0 : ℂ)) : Continuous (fun _ : Fin (p+1) → ℝ => (0 : ℂ)))
      have hd' (i x) : HasFDerivAt (F i) (D i x) x := by
        by_cases hi : i = j
        · simpa only [F,D,hi, ↓reduceIte] using (hf.differentiable (by simp only [ne_eq, one_ne_zero, not_false_eq_true]) x).hasFDerivAt
        · simpa only [F,D,if_neg hi] using (hasFDerivAt_const (0 : ℂ) x (𝕜 := ℝ))
      have hs (x) : (∑ i, D i x (Pi.single i 1)) = fderiv ℝ f x (Pi.single j 1) := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, D]
        · intro i _ hij
          simp only [hij, ↓reduceIte, zero_apply, D]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      have H := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
        (0 : Fin (p+1) → ℝ) (fun _ => T) (fun _ => hT.le) F D ∅
        Set.countable_empty (fun i => (hc i).continuousOn) (fun x _ i => hd' i x)
        (by simp_rw [hs]; exact ((hf.continuous_fderiv (by simp only [ne_eq, one_ne_zero, not_false_eq_true])).clm_apply
              continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
      simp_rw [hs] at H
      refine H.trans (Finset.sum_eq_zero fun i _ => ?_)
      by_cases hi : i = j
      · subst i
        simp only [Pi.zero_comp, ↓reduceIte, hface, Pi.zero_apply, sub_self, F]
      · simp only [Pi.zero_comp, hi, ↓reduceIte, integral_zero, Pi.zero_apply, sub_self, F]
    have weightBound (k : Fin d → ℤ) :
        1 + (∑ j, (k j : ℝ)^2)^s' ≤
          2 + (d : ℝ)^((m : ℝ)-1) * ∑ j, ((k j : ℝ)^2)^m := by
      let q (j : Fin d) := (k j : ℝ)^2
      have hq (j) : 0 ≤ q j := sq_nonneg _
      have h1 : 1 ≤ (m : ℝ) := by
        exact_mod_cast (show 1 ≤ m by
          by_contra! H
          have : m = 0 := by omega
          simp only [this, CharP.cast_eq_zero] at hm
          linarith)
      have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := q) h1
        (fun j _ => hq j)
      simp only [Finset.card_univ,Fintype.card_fin,Real.rpow_natCast] at hpow
      change 1 + (∑ j, q j)^s' ≤ 2 + _
      by_cases hsum : 1 ≤ ∑ j, q j
      · have h := Real.rpow_le_rpow_of_exponent_le hsum hm.le
        rw [Real.rpow_natCast] at h
        exact add_le_add (by norm_num) (h.trans hpow)
      · have h := Real.rpow_le_one (Finset.sum_nonneg fun j _ => hq j) (le_of_not_ge hsum) hs'
        have hn : 0 ≤ (d : ℝ)^((m : ℝ)-1) * ∑ j, ((k j : ℝ)^2)^m := by positivity
        linarith only [h,hn]
    have parsevalContinuous (v : TorusFun d ι) (i : ι) (hv : Continuous (fun x => v x i)) :
        HasSum (fun k => ‖fourierCoeff v k i‖ ^ 2)
          ((T^d)⁻¹ * ∫ x in torusBox d, (v x i)^2) := by
      let w : TorusFun d ι := fun x _ => v x i
      have hw : MemL2 w := fun _ => (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).2
        ((hv.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      exact AetherFourier.box_parseval w hw i
    have charFace {p : ℕ} (j : Fin (p+1)) (k : Fin (p+1) → ℤ) (y : Fin p → ℝ) :
        fourierChar k (j.insertNth T y) = fourierChar k (j.insertNth 0 y) := by
      unfold fourierChar pairing
      rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove (fun i => (k i : ℝ) * j.insertNth (α := fun _ => ℝ) 0 y i) j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add,
        Complex.ofReal_add,add_mul,Complex.exp_add]
      have h : (((k j : ℝ) * T : ℝ) : ℂ) * Complex.I = k j * (2 * Real.pi * Complex.I) := by
        dsimp [T]; push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have charDeriv {p : ℕ} (k : Fin p → ℤ) (j : Fin p) (x : Fin p → ℝ) :
        fderiv ℝ (fourierChar k) x (Pi.single j 1) =
          fourierChar k x * (k j : ℂ) * Complex.I := by
      let L : (Fin p → ℝ) →L[ℝ] ℝ := ∑ i, (k i : ℝ) • ContinuousLinearMap.proj i
      have hL (z) : L z = pairing k z := by simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pairing, L]
      have h := ((Complex.ofRealCLM.hasFDerivAt.comp x L.hasFDerivAt).mul_const Complex.I)
      have h' := ((Complex.hasDerivAt_exp ((L x : ℂ)*Complex.I)).hasFDerivAt.restrictScalars ℝ).comp x h
      have E : fourierChar k = fun z => Complex.exp ((L z : ℂ) * Complex.I) := by
        funext z; rw [hL]; rfl
      rw [E]
      refine (congrArg (fun l : (Fin p → ℝ) →L[ℝ] ℂ => l (Pi.single j 1)) h'.fderiv).trans ?_
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, ContinuousLinearMap.comp_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, L]
      <;> ring
    have coeffDiff {p : ℕ} (j : Fin (p+1)) (k : Fin (p+1) → ℤ)
        (f : (Fin (p+1) → ℝ) → ℂ) (hf : ContDiff ℝ 1 f)
        (hface : ∀ y, f (j.insertNth T y) = f (j.insertNth 0 y)) :
        (∫ x in torusBox (p+1), fderiv ℝ f x (Pi.single j 1) * fourierChar (-k) x) =
          ((k j : ℂ) * Complex.I) * ∫ x in torusBox (p+1), f x * fourierChar (-k) x := by
      let e := fourierChar (-k)
      have he' : ContDiff ℝ 1 e := (charSmooth (-k)).of_le le_top
      have hp := periodicIntegral j (fun x => f x * e x) (hf.mul he') (fun y => by
        rw [hface y, show e (j.insertNth T y) = e (j.insertNth 0 y) from charFace j (-k) y])
      have heD (x) := charDeriv (-k) j x
      let c := (k j : ℂ) * Complex.I
      have hprod (x) : fderiv ℝ (fun y => f y * e y) x (Pi.single j 1) =
          fderiv ℝ f x (Pi.single j 1) * e x - c * (f x * e x) := by
        rw [fderiv_fun_mul (hf.differentiable (by simp only [ne_eq, one_ne_zero, not_false_eq_true]) x) (he'.differentiable (by simp only [ne_eq, one_ne_zero, not_false_eq_true]) x)]
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
        change f x * fderiv ℝ (fourierChar (-k)) x _ + _ = _
        rw [heD]
        simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, e, c]
        ring
      have hA : Continuous (fun x => fderiv ℝ f x (Pi.single j 1) * e x) :=
        ((hf.continuous_fderiv (by simp only [ne_eq, one_ne_zero, not_false_eq_true])).clm_apply continuous_const).mul he'.continuous
      have hB : Continuous (fun x => c * (f x * e x)) :=
        continuous_const.mul (hf.continuous.mul he'.continuous)
      simp_rw [hprod] at hp
      unfold torusBox at hp
      rw [integral_sub (hA.continuousOn.integrableOn_compact isCompact_Icc)
        (hB.continuousOn.integrableOn_compact isCompact_Icc), integral_const_mul] at hp
      exact sub_eq_zero.mp hp
    let D {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :=
      fderiv ℝ f x (Pi.single j 1)
    have iterCoeff {p : ℕ} (j : Fin (p+1)) (r : ℕ)
        (f : (Fin (p+1) → ℝ) → ℝ) (hf : ContDiff ℝ r f)
        (hper : ∀ x, f (x + Pi.single j T) = f x) :
        let g := (D j)^[r] f
        Continuous g ∧ ∀ k : Fin (p+1) → ℤ,
          (∫ x in torusBox (p+1), (g x : ℂ) * fourierChar (-k) x) =
            ((k j : ℂ) * Complex.I)^r *
              ∫ x in torusBox (p+1), (f x : ℂ) * fourierChar (-k) x := by
      induction r generalizing f with
      | zero => exact ⟨hf.continuous,fun k => by simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]⟩
      | succ r ih =>
        let u : Fin (p+1) → ℝ := Pi.single j 1
        let Df := fun x => fderiv ℝ f x u
        have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
        have hs : ContDiff ℝ r Df :=
          (hf.fderiv_right (by simp only [Nat.cast_add, Nat.cast_one, Std.le_refl])).clm_apply contDiff_const
        have hD (x) : Df (x + Pi.single j T) = Df x := by
          unfold Df
          rw [← fderiv_comp_add_right, show (fun x => f (x + Pi.single j T)) = f from funext hper]
        obtain ⟨hg,hgk⟩ := ih Df hs hD
        simp only [Function.iterate_succ_apply]
        refine ⟨hg,fun k => ?_⟩
        change (∫ x in torusBox (p+1), (((D j)^[r] Df x : ℝ) : ℂ) * _) = _
        have hfce (y : Fin p → ℝ) :
            f (j.insertNth T y) = f (j.insertNth 0 y) := by
          convert hper (j.insertNth 0 y) using 2
          apply funext
          rw [Fin.forall_iff_succAbove j]
          simp only [Fin.insertNth_apply_same, Pi.add_apply, Pi.single_eq_same, zero_add, Fin.insertNth_apply_succAbove,
    ne_eq, Fin.succAbove_ne, not_false_eq_true, Pi.single_eq_of_ne, add_zero, implies_true, and_self]
        have h := coeffDiff j k (fun x => (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp h1)
          (fun y => congrArg Complex.ofReal (hfce y))
        have hd (x) : fderiv ℝ (fun z => (f z : ℂ)) x u = (Df x : ℂ) := by
          exact congrArg (fun L : (Fin (p+1) → ℝ) →L[ℝ] ℂ => L u)
            ((Complex.ofRealCLM.hasFDerivAt.comp x (h1.differentiable (by simp only [ne_eq, one_ne_zero, not_false_eq_true]) x).hasFDerivAt).fderiv)
        change (∫ x in torusBox (p+1), fderiv ℝ (fun z => (f z : ℂ)) x u * _) = _ at h
        simp_rw [hd] at h
        rw [hgk, h, pow_succ]; ring
    have hstep {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (hf : ContDiff ℝ m f)
        (hper : ∀ x, f (x + Pi.single j T) = f x) :
        let g := (D j)^[m] f
        Continuous g ∧ ∀ k : Fin p → ℤ,
          (∫ x in torusBox p, (g x : ℂ) * fourierChar (-k) x) =
            ((k j : ℂ) * Complex.I)^m *
              ∫ x in torusBox p, (f x : ℂ) * fourierChar (-k) x := by
      cases p with
      | zero => exact Fin.elim0 j
      | succ p => exact iterCoeff j m f hf hper
    have directionSum (v : TorusFun d ι) (i : ι) (j : Fin d) (hv : ContDiff ℝ m (fun x => v x i))
        (hp : ∀ j x, v (x + Pi.single j T) i = v x i) :
        HasSum (fun k : Fin d → ℤ => ((k j : ℝ)^2)^m * ‖fourierCoeff v k i‖^2)
          ((T^d)⁻¹ * ∫ x in torusBox d, ((D j)^[m] (fun x => v x i) x)^2) := by
      let g := (D j)^[m] (fun x => v x i)
      obtain ⟨hg,hkg⟩ := hstep j _ hv (hp j)
      let w : TorusFun d ι := fun x _ => g x
      have hc (k) : fourierCoeff w k i = ((k j : ℂ)*Complex.I)^m * fourierCoeff v k i := by
        unfold fourierCoeff
        change _ * (∫ x in torusBox d, (((D j)^[m] (fun x => v x i) x : ℝ) : ℂ) * _) = _
        rw [hkg]
        ring
      apply (parsevalContinuous w i hg).congr_fun
      intro k
      rw [hc]
      have hsq (t : ℝ) : (|t|^m)^2 = (t^2)^m := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
      simp only [mul_pow, Complex.norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_I, one_pow, mul_one, hsq]
    have smoothSummable (v : TorusFun d ι) (i : ι) (hv : ContDiff ℝ m (fun x => v x i))
        (hp : ∀ j x, v (x + Pi.single j T) i = v x i) :
        Summable (fun k => (1 + (∑ j, (k j : ℝ)^2)^s') * ‖fourierCoeff v k i‖^2) := by
      let A (k : Fin d → ℤ) := ‖fourierCoeff v k i‖^2
      have h0 : Summable A := (parsevalContinuous v i hv.continuous).summable
      have hj (j : Fin d) : Summable (fun k : Fin d → ℤ => ((k j : ℝ)^2)^m * A k) :=
        (directionSum v i j hv hp).summable
      apply Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_right (weightBound k) (sq_nonneg _))
      have hfin := summable_sum (s := Finset.univ) (fun j _ => hj j)
      apply ((h0.mul_left 2).add (hfin.mul_left ((d : ℝ)^((m : ℝ)-1)))).congr
      intro k
      rw [← Finset.sum_mul]
      dsimp [A]
      ring
    let U := (d : ℝ)^((m : ℝ)-1)
    let V := T^d / 2
    have hu : 0 ≤ U := by dsimp [U]; positivity
    have hv0 : 0 ≤ V := by dsimp [V]; positivity
    have vol : (volume (torusBox d)).toReal = T^d := by
      simp only [torusBox,
    Real.volume_Icc_pi_toReal (show (0 : Fin d → ℝ) ≤ (fun _ => 2 * Real.pi) from fun _ => Real.two_pi_pos.le),
    Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, T]
    let A (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) := ‖fourierCoeff v k i‖^2
    let W (k : Fin d → ℤ) := 1 + (∑ j, (k j : ℝ)^2)^s'
    have normEq (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i) :
        sobolevNorm s' v = ENNReal.ofReal (V * ∑ i, ∑' k, W k * A v k i)^((1:ℝ)/2) := by
      have Ss (i : ι) : Summable (fun k => W k * A v k i) := smoothSummable v i (hv i) (hp i)
      have SS := hasSum_sum (s := Finset.univ) (fun i _ => (Ss i).hasSum)
      have SV := SS.mul_left V
      unfold sobolevNorm
      congr 1
      calc
        _ = ∑' k, ENNReal.ofReal (V * ∑ i, W k * A v k i) := by
          congr 1; funext k
          rw [← Finset.mul_sum, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hv0 (by dsimp [W]; positivity)),
            ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
          simp only [A, ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]; rfl
        _ = ENNReal.ofReal (V * ∑ i, ∑' k, W k * A v k i) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by dsimp [W,A]; positivity) SV.summable,SV.tsum_eq]
    have smoothMem (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i) : MemSobolev s' v := by
      constructor
      · intro i
        have hc := (hv i).continuous
        exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
          ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      rw [normEq v hv hp]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have energyBound (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i)
        (b : ℝ) (hb : 0 ≤ b)
        (h0 : ∀ i x, x ∈ torusBox d → |v x i| ≤ b)
        (hm' : ∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) :
        sobolevNorm s' v ≤
          (ENNReal.ofReal (V * (Fintype.card ι : ℝ) * (2 + U*d) * b^2)) ^ ((1 : ℝ)/2) := by
      have H (f : (Fin d → ℝ) → ℝ) (hb' : ∀ x ∈ torusBox d, |f x| ≤ b) :
          (T^d)⁻¹ * (∫ x in torusBox d, (f x)^2) ≤ b^2 := by
        letI : IsFiniteMeasure (torusMeasure d) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
        have bound : (∫ x in torusBox d, (f x)^2) ≤ ∫ _ in torusBox d, b^2 := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
          filter_upwards [ae_restrict_mem (μ := volume) (s := torusBox d) measurableSet_Icc] with x hx
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb' x hx) 2
        calc
          _ ≤ _ := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr (pow_nonneg hT.le _))
          _ = b^2 := by rw [setIntegral_const,Measure.real,vol,smul_eq_mul,inv_mul_cancel_left₀ (pow_ne_zero d hT.ne')]
      have hi (i : ι) : (∑' k, W k * A v k i) ≤ (2 + U*d)*b^2 := by
        have S := parsevalContinuous v i (hv i).continuous
        have M (j : Fin d) := directionSum v i j (hv i) (hp i)
        have F := hasSum_sum (s := Finset.univ) (fun j _ => M j)
        have B := (S.mul_left 2).add (F.mul_left U)
        refine (hasSum_le (fun k => ?_) (smoothSummable v i (hv i) (hp i)).hasSum B).trans ?_
        · rw [← Finset.sum_mul]
          calc
            _ ≤ (2 + U * ∑ j, ((k j : ℝ)^2)^m) * ‖fourierCoeff v k i‖^2 :=
              mul_le_mul_of_nonneg_right (weightBound k) (sq_nonneg _)
            _ = _ := by ring
        · have hzero := H _ (h0 i)
          have hfin := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => H _ (hm' i j))
          simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hfin
          nlinarith only [hzero,mul_le_mul_of_nonneg_left hfin hu]
      rw [normEq v hv hp]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply ENNReal.ofReal_le_ofReal
      have hf := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hi i)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
      exact (mul_le_mul_of_nonneg_left hf hv0).trans_eq (by ring)
    exact ⟨smoothMem,energyBound⟩

end FourierNeuralOperator
