-- Prove2me | solution 1 for Kyprianou.Ch07.positiveJumpFirstSecondTailCharacteristicTransformsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:54:49.337824+00:00
-- url     : https://prove2.me/submissions/864b5a51-3a87-48f8-9c18-69dc8a3dd30c

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

/-- A finite nonnegative kernel integrated over a sigma-finite measure gives
    a finite marginal density, whose characteristic transform is the iterated
    integral of the weighted exponential. -/
private theorem kernelMarginal (M : Measure ℝ) [SFinite M]
    (K : ℝ × ℝ → ℝ≥0∞) (hK : Measurable K)
    (hFin : (∫⁻ z, ∫⁻ x, K (z,x) ∂volume ∂M) < ⊤) :
    let G (x : ℝ) := ∫⁻ z, K (z,x) ∂M
    let Q := volume.withDensity G
    Q univ < ⊤ ∧
    ∀ θ : ℝ, charFun Q θ =
      ∫ z, ∫ x, (K (z,x)).toReal • Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I) ∂volume ∂M := by
  classical
  dsimp only
  let G (x : ℝ) := ∫⁻ z, K (z,x) ∂M
  have hG : Measurable G := Measurable.lintegral_prod_left (f := fun z x => K (z,x)) hK
  have hSwap : (∫⁻ x, G x ∂volume) = ∫⁻ z, ∫⁻ x, K (z,x) ∂volume ∂M :=
    (lintegral_lintegral_swap (f := fun z x => K (z,x)) hK.aemeasurable).symm
  have hGFin : (∫⁻ x, G x ∂volume) < ⊤ := hSwap ▸ hFin
  have hProd : (∫⁻ p, K p ∂(M.prod volume)) < ⊤ := by
    rw [lintegral_prod K hK.aemeasurable]
    exact hFin
  have hGae : ∀ᵐ x ∂(volume : Measure ℝ), G x < ⊤ :=
    ae_lt_top hG hGFin.ne
  refine ⟨by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]; exact hGFin,?_⟩
  intro θ
  let E (x : ℝ) := Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)
  have hE (x : ℝ) : ‖E x‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  let H (p : ℝ × ℝ) := (K p).toReal • E p.2
  have hH : Integrable H (M.prod volume) := by
    refine ⟨(show Measurable H from hK.ennreal_toReal.smul (by fun_prop)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    apply lt_of_le_of_lt _ hProd
    apply lintegral_mono
    intro p
    simp only [H,norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,hE,mul_one]
    exact ENNReal.ofReal_toReal_le
  rw [charFun_apply_real]
  change (∫ x, E x ∂volume.withDensity G) = _
  rw [integral_withDensity_eq_integral_toReal_smul hG hGae]
  rw [integral_integral_swap (f := fun z x => H (z,x)) hH]
  apply integral_congr_ae
  filter_upwards [hGae] with x hx
  have hKi : ∫⁻ z, K (z,x) ∂M ≠ ⊤ := hx.ne
  have hKm : Measurable (fun z => K (z,x)) := hK.comp (measurable_id.prodMk measurable_const)
  have hKae : ∀ᵐ z ∂M, K (z,x) < ⊤ :=
    ae_lt_top hKm hKi
  have hEq : (∫ z, (K (z,x)).toReal ∂M) = (G x).toReal := by
    rw [integral_toReal hKm.aemeasurable hKae]
  change (G x).toReal • E x = ∫ z, (K (z,x)).toReal • E x ∂M
  rw [integral_smul_const,hEq]

/-- First and second integrated exponential identities. -/
private theorem expIntegrals (c : ℂ) (z : ℝ) :
    c * (∫ x in (0:ℝ)..z, Complex.exp (c*(x:ℂ))) = Complex.exp (c*(z:ℂ)) - 1 ∧
    c^2 * (∫ x in (0:ℝ)..z, (↑(z-x):ℂ)*Complex.exp (c*(x:ℂ))) =
      Complex.exp (c*(z:ℂ)) - 1 - c*(z:ℂ) := by
  have hcast (x : ℝ) : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
    exact Complex.ofRealCLM.hasDerivAt (x := x)
  have he (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (c*(y:ℂ)))
      (c*Complex.exp (c*(x:ℂ))) x := by
    convert ((hcast x).const_mul c).cexp using 1 <;> ring
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => he x) ((by fun_prop : Continuous (fun x : ℝ => c*Complex.exp (c*(x:ℂ)))).intervalIntegrable 0 z)
    simpa using h
  · rw [← intervalIntegral.integral_const_mul]
    let F (x : ℝ) := (1+c*(↑(z-x):ℂ))*Complex.exp (c*(x:ℂ))
    have hF (x : ℝ) : HasDerivAt F
        (c^2*((↑(z-x):ℂ)*Complex.exp (c*(x:ℂ)))) x := by
      have h := ((hasDerivAt_const x (1:ℂ)).add
        (((hasDerivAt_const x (z:ℂ)).sub (hcast x)).const_mul c)).mul (he x)
      convert h using 1 <;> try rfl
      · funext y
        dsimp [F]
        push_cast
        ring
      · change c^2*((↑(z-x):ℂ)*Complex.exp (c*(x:ℂ))) = _
        simp only [Pi.add_apply,Pi.sub_apply,Complex.ofReal_sub]
        ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF x) ((by fun_prop : Continuous (fun x : ℝ => c^2*((↑(z-x):ℂ)*Complex.exp (c*(x:ℂ))))).intervalIntegrable 0 z)
    change (∫ x in (0:ℝ)..z, c^2*((↑(z-x):ℂ)*Complex.exp (c*(x:ℂ)))) = _ at h
    rw [h]
    simp [F]
    ring

/-- First and second positive tail densities: their finite characteristic
    transforms reproduce the once and twice compensated jump integrals. -/
theorem solution (M : Measure ℝ) [SFinite M]
    (hPos : M (Iic 0) = 0) (second : Bool)
    (hMom : (∫⁻ z, ENNReal.ofReal (if second then (max z 0)^2 else max z 0) ∂M) < ⊤) :
    let G (x : ℝ) := if 0 < x then
      if second then ∫⁻ z, ENNReal.ofReal (z-x) ∂M else M (Ioi x) else 0
    let Q := volume.withDensity G
    Q univ < ⊤ ∧
    ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (if second then c^2 else c) * charFun Q θ =
        ∫ z, if second then Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)
          else Complex.exp (c*(z:ℂ))-1 ∂M := by
  classical
  dsimp only
  let K (p : ℝ × ℝ) : ENNReal :=
    if 0 < p.2 ∧ p.2 < p.1 then
      (if second then ENNReal.ofReal (p.1-p.2) else 1) else 0
  have hK : Measurable K := by
    have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
    exact Measurable.ite hm (by cases second <;> simp <;> fun_prop) measurable_const
  have hBound (z : ℝ) : (∫⁻ x, K (z,x) ∂volume) ≤
      ENNReal.ofReal (if second then (max z 0)^2 else max z 0) := by
    let A := Ioo (0:ℝ) z
    let B := if second then ENNReal.ofReal (max z 0) else 1
    have h : ∀ x : ℝ, K (z,x) ≤ A.indicator (fun _ => B) x := by
      intro x
      by_cases hx : x ∈ A
      · have hx' : 0 < x ∧ x < z := hx
        rw [indicator_of_mem hx]
        change (if 0 < x ∧ x < z then (if second then ENNReal.ofReal (z-x) else 1) else 0) ≤ B
        rw [if_pos hx']
        cases second
        · rfl
        · apply ENNReal.ofReal_le_ofReal
          exact le_trans (by linarith [hx'.1]) (le_max_left _ _)
      · have hx' : ¬ (0 < x ∧ x < z) := hx
        simp [K,hx',indicator_of_notMem hx]
    calc
      _ ≤ ∫⁻ x, A.indicator (fun _ => B) x ∂volume := lintegral_mono h
      _ = B * volume A := by rw [lintegral_indicator measurableSet_Ioo,lintegral_const,Measure.restrict_apply_univ]
      _ = _ := by
        rw [show volume A = ENNReal.ofReal (max z 0) by
          simp [A,Real.volume_Ioo,ENNReal.ofReal_max]]
        dsimp [B]
        split <;> simp [pow_two,ENNReal.ofReal_mul (le_max_right _ _)]
  have hFin : (∫⁻ z, ∫⁻ x, K (z,x) ∂volume ∂M) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono hBound) hMom
  have hDensity (x : ℝ) : (∫⁻ z, K (z,x) ∂M) =
      if 0 < x then
        if second then ∫⁻ z, ENNReal.ofReal (z-x) ∂M else M (Ioi x) else 0 := by
    by_cases hx : 0 < x
    · simp only [hx,if_true]
      cases second
      · simp only [Bool.false_eq_true,if_false]
        have eq : (fun z : ℝ => K (z,x)) = (Ioi x).indicator (fun _ => (1:ENNReal)) := by
          funext z
          by_cases hz : x < z <;> simp [K,hx,hz]
        rw [eq,lintegral_indicator measurableSet_Ioi,lintegral_const,Measure.restrict_apply_univ,one_mul]
      · simp only [if_true]
        apply lintegral_congr
        intro z
        by_cases hz : x < z
        · simp [K,hx,hz]
        · simp [K,hx,hz,ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hz))]
    · simp only [hx,if_false]
      have eq : (fun z : ℝ => K (z,x)) = 0 := by
        funext z
        simp [K,hx]
      rw [eq]; exact lintegral_zero
  obtain ⟨hQ,hChar⟩ := kernelMarginal M K hK hFin
  have hG := funext hDensity
  rw [hG] at hQ hChar
  refine ⟨hQ,?_⟩
  intro θ
  let c : ℂ := (θ:ℂ)*Complex.I
  rw [hChar θ,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hPos] with z hz
  have hz' : 0 < z := lt_of_not_ge hz
  have hSlice : (∫ x, (K (z,x)).toReal • Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)) =
      ∫ x in (0:ℝ)..z, (if second then (↑(z-x):ℂ) else 1)*Complex.exp (c*(x:ℂ)) := by
    let A := Ioo (0:ℝ) z
    have hEq : (fun x : ℝ => (K (z,x)).toReal • Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)) =
        A.indicator (fun x => (if second then (↑(z-x):ℂ) else 1)*Complex.exp (c*(x:ℂ))) := by
      funext x
      by_cases hx : x ∈ A
      · have hx' : 0 < x ∧ x < z := hx
        cases second <;> simp [K,hx',indicator_of_mem hx,c,Complex.real_smul,ENNReal.toReal_ofReal (sub_nonneg.mpr hx'.2.le)] <;> ring_nf <;> simp
      · have hx' : ¬ (0 < x ∧ x < z) := hx
        simp [K,hx',indicator_of_notMem hx]
    rw [hEq,integral_indicator measurableSet_Ioo,intervalIntegral.integral_of_le hz'.le,integral_Ioc_eq_integral_Ioo]
  rw [hSlice]
  cases second
  · simpa [c] using (expIntegrals c z).1
  · simpa using (expIntegrals c z).2
