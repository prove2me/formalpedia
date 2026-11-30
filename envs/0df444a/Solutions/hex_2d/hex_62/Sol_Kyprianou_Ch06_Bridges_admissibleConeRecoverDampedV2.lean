-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissibleConeRecoverDampedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:41:40.869953+00:00
-- url     : https://prove2.me/submissions/b2db2daf-1fdd-486c-8a76-db2e11694a5f

import Theorems.hex_86.hex_89.Thm_Kyprianou_Ch06_Bridges_continuousComplexPowerDividedDifferenceV2
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private abbrev U := Set.Icc (0 : Real) 1
private abbrev K := U × U × U
private noncomputable def D (q : K) : Real := 2-(q.1 : Real)-(q.2.1 : Real)
private def C0 : Set K := {q | (q.1 : Real) = 1 ∧ (q.2.1 : Real) = 1}
private noncomputable def T (q : K) : NNReal := (-Real.log (q.1 : Real)).toNNReal
private noncomputable def X (q : K) : Real := -Real.log (q.2.1 : Real)
private noncomputable def B (q : K) : NNReal := (D q)⁻¹.toNNReal
private noncomputable def H (positive : Bool) (q : K) : NNReal × Real :=
  (T q, if positive then X q else -X q)
private theorem hT (q : K) : (T q : Real) = -Real.log (q.1 : Real) :=
  Real.coe_toNNReal _ (neg_nonneg.mpr (Real.log_nonpos q.1.2.1 q.1.2.2))
private theorem hX (q : K) : 0 ≤ X q :=
  neg_nonneg.mpr (Real.log_nonpos q.2.1.2.1 q.2.1.2.2)
private theorem hD (q : K) : 0 ≤ D q := by
  dsimp [D]; linarith [q.1.2.2,q.2.1.2.2]
private theorem hDpos (q : K) (hq : q ∉ C0) : 0 < D q := by
  by_contra! hn
  have hz := hD q
  have hv := q.1.2.2
  have hw := q.2.1.2.2
  apply hq
  change (q.1 : Real) = 1 ∧ (q.2.1 : Real) = 1
  dsimp [D] at hn hz
  exact ⟨by linarith,by linarith⟩
private theorem hC : MeasurableSet C0 := by
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)
private theorem hHm (positive : Bool) : Measurable (H positive) := by
  unfold H T X
  split_ifs <;> fun_prop
private theorem hBm : Measurable B := by unfold B D; fun_prop
private theorem hHabs (positive : Bool) (q : K) : |(H positive q).2| = X q := by
  cases positive <;> simp [H,abs_of_nonneg (hX q)]
private theorem hB (q : K) : (B q : Real) = (D q)⁻¹ := by
  unfold B
  exact Real.coe_toNNReal _ (inv_nonneg.mpr (hD q))
private theorem truncatedBound (q : K) (hv : 0 < (q.1 : Real)) (hw : 0 < (q.2.1 : Real)) :
    min 1 ((T q : Real)+X q) ≤ 2*D q := by
  let r := (T q : Real)+X q
  have hr : 0 ≤ r := add_nonneg (T q).2 (hX q)
  have he : Real.exp (-r) = (q.1 : Real)*(q.2.1 : Real) := by
    dsimp [r]; rw [hT]; unfold X
    rw [neg_add,neg_neg,neg_neg,Real.exp_add,Real.exp_log hv,Real.exp_log hw]
  have hd : 1-Real.exp (-r) ≤ D q := by
    rw [he]; dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr q.1.2.2) (sub_nonneg.mpr q.2.1.2.2)]
  have hh := Real.add_one_le_exp r
  have hmul := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-r)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hmul
  have hlow : r/(1+r) ≤ 1-Real.exp (-r) := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [hmul]
  have hle : min 1 r ≤ 2*(r/(1+r)) := by
    by_cases h : r ≤ 1
    · rw [min_eq_right h]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by linarith)).mpr
      nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
    · rw [min_eq_left (le_of_not_ge h),← mul_div_assoc]
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
  linarith

theorem solution (positive : Bool) (mu : Measure (NNReal × Real))
    [IsProbabilityMeasure mu]
    (lam : FiniteMeasure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1))
    (hgraph : ∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
      (q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real)) = 1-(q.1 : Real))
    (hpos : ∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
      0 < (q.1 : Real) ∧ 0 < (q.2.1 : Real))
    (htransform : ∀ (a b : Complex) (P Q G H : C(Set.Icc (0 : Real) 1,Complex)),
        (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) →
        (∀ x, Q x - 1 = (↑(1-(x : Real)) : Complex)*H x) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → P x = Complex.exp (-a*(t : Complex))) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → Q x = Complex.exp (-b*(t : Complex))) →
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (∫ q, (↑(q.2.2 : Real) : Complex)*G q.1 +
            (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1 ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)))) :
    ∃ (d b : Real) (J : Measure (NNReal × Real)),
      0 ≤ d ∧ 0 ≤ b ∧ J {(0,0)} = 0 ∧
      J {z | if positive then z.2 < 0 else 0 < z.2} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      ∀ (a c : Complex), 0 < a.re → 0 < c.re →
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (-a*(d : Complex)-c*(b : Complex) +
            ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J) := by
  classical
  let L : Measure K := lam
  let L0 := L.restrict C0
  let L1 := L.restrict C0ᶜ
  let W := L1.withDensity (fun q => (B q : ENNReal))
  let J := W.map (H positive)
  let d := ∫ q, (q.2.2 : Real) ∂L0
  let b := ∫ q, 1-(q.2.2 : Real) ∂L0
  have hd : 0 ≤ d := integral_nonneg fun q => q.2.2.2.1
  have hb : 0 ≤ b := integral_nonneg fun q => sub_nonneg.mpr q.2.2.2.2
  have hL : L0 + L1 = L := Measure.restrict_add_restrict_compl hC
  have hGood : ∀ᵐ q ∂L1, q ∉ C0 ∧ 0 < (q.1 : Real) ∧ 0 < (q.2.1 : Real) := by
    have hp : ∀ᵐ q ∂L1, 0 < (q.1 : Real) ∧ 0 < (q.2.1 : Real) := ae_mono Measure.restrict_le_self hpos
    filter_upwards [hp,ae_restrict_mem hC.compl] with q hp hq
    exact ⟨hq,hp⟩
  have hm (q : K) : (H positive q).1 = 0 ∧ (H positive q).2 = 0 →
      (0 < (q.1 : Real) ∧ 0 < (q.2.1 : Real)) → q ∈ C0 := by
    intro hh hp
    have ht := congrArg (fun x : NNReal => (x : Real)) hh.1
    change (T q : Real) = 0 at ht
    rw [hT] at ht
    have hx : X q = 0 := by
      rw [← hHabs positive q,hh.2,abs_zero]
    unfold X at hx
    change (q.1 : Real) = 1 ∧ (q.2.1 : Real) = 1
    constructor
    · have he := Real.exp_log hp.1
      rw [show Real.log (q.1 : Real) = 0 by linarith,Real.exp_zero] at he
      exact he.symm
    · have he := Real.exp_log hp.2
      rw [show Real.log (q.2.1 : Real) = 0 by linarith,Real.exp_zero] at he
      exact he.symm
  have hJ0 : J {(0,0)} = 0 := by
    dsimp [J,W]
    rw [Measure.map_apply (hHm positive) (measurableSet_singleton _),withDensity_apply _
      ((hHm positive) (measurableSet_singleton _))]
    have hz : ∀ᵐ q ∂L1, q ∉ (H positive) ⁻¹' {(0,0)} := by
      filter_upwards [hGood] with q hq hn
      have he : H positive q = (0,0) := hn
      exact hq.1 (hm q ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩ hq.2)
    have hnull : L1 ((H positive) ⁻¹' {(0,0)}) = 0 := by
      have h := ae_iff.mp hz
      simpa only [not_not, setOf_mem_eq] using h
    rw [Measure.restrict_eq_zero.mpr hnull,lintegral_zero_measure]
  have hJsign : J {z | if positive then z.2 < 0 else 0 < z.2} = 0 := by
    have he : H positive ⁻¹' {z | if positive then z.2 < 0 else 0 < z.2} = ∅ := by
      ext q
      have hx := hX q
      cases positive <;> simp [H,not_lt.mpr hx]
    have hs : MeasurableSet {z : NNReal × Real | if positive then z.2 < 0 else 0 < z.2} := by
      cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        exact measurableSet_lt (by fun_prop) (by fun_prop)
    change W.map (H positive) _ = 0
    rw [Measure.map_apply (hHm positive) hs,he,measure_empty]
  let m (z : NNReal × Real) := min 1 ((z.1 : Real)+|z.2|)
  have hmm : Measurable m := by unfold m; fun_prop
  have hi : Integrable m J := by
    change Integrable m (W.map (H positive))
    rw [integrable_map_measure hmm.aestronglyMeasurable (hHm positive).aemeasurable]
    change Integrable (m ∘ H positive) (L1.withDensity (fun q => (B q : ENNReal)))
    rw [integrable_withDensity_iff_integrable_smul hBm]
    apply (integrable_const (2:Real)).mono' ((hBm.coe_nnreal_real).mul
      (hmm.comp (hHm positive))).aestronglyMeasurable
    filter_upwards [hGood] with q hq
    change ‖(B q : Real)*m (H positive q)‖ ≤ 2
    have hm0 : 0 ≤ m (H positive q) := le_min zero_le_one (add_nonneg (H positive q).1.2 (abs_nonneg _))
    calc
      ‖(B q : Real)*m (H positive q)‖ = (B q : Real)*m (H positive q) := Real.norm_of_nonneg (mul_nonneg (B q).2 hm0)
      _ ≤ 2 := ?_
    rw [hB]
    have hD0 := hDpos q hq.1
    have he : m (H positive q) = min 1 ((T q : Real)+X q) := by
      change min 1 (((H positive q).1 : Real) + |(H positive q).2|) = _
      rw [hHabs]; rfl
    have hle : m (H positive q) ≤ 2*D q := by rw [he]; exact truncatedBound q hq.2.1 hq.2.2
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hD0).mpr hle
  refine ⟨d,b,J,hd,hb,hJ0,hJsign,hi,?_⟩
  intro a c ha hc
  obtain ⟨P,G,hP0,hP,hG1,hPV⟩ := Bridges.continuousComplexPowerDividedDifferenceV2 a ha
  obtain ⟨Q,R,hQ0,hQ,hR1,hQW⟩ := Bridges.continuousComplexPowerDividedDifferenceV2 c hc
  let F : C(K,Complex) := ⟨fun q => (↑(q.2.2 : Real) : Complex)*G q.1 +
    (↑(1-(q.2.2 : Real)) : Complex)*P q.1*R q.2.1,by fun_prop⟩
  let E (z : NNReal × Real) := Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1
  have hF (q : K) (hq : (q.2.2 : Real)*D q = 1-(q.1 : Real))
      (hp : 0 < (q.1 : Real) ∧ 0 < (q.2.1 : Real)) :
      (↑(D q) : Complex)*F q = E (H positive q) := by
    have hq' : (1-(q.2.2 : Real))*D q = 1-(q.2.1 : Real) := by dsimp [D] at *; nlinarith only [hq]
    have ht := congrArg Complex.ofReal hq
    have hx := congrArg Complex.ofReal hq'
    have hv := hPV q.1 (T q : Real) (T q).2 (by rw [hT,neg_neg,Real.exp_log hp.1])
    have hw := hQW q.2.1 (X q) (hX q) (by unfold X; rw [neg_neg,Real.exp_log hp.2])
    change (↑(D q) : Complex)*((↑(q.2.2 : Real) : Complex)*G q.1 +
      (↑(1-(q.2.2 : Real)) : Complex)*P q.1*R q.2.1) = _
    calc
      _ = (↑(1-(q.1 : Real)) : Complex)*G q.1 +
          P q.1*((↑(1-(q.2.1 : Real)) : Complex)*R q.2.1) := by
        dsimp [D] at ht hx ⊢
        push_cast at ht hx ⊢
        linear_combination G q.1*ht + P q.1*R q.2.1*hx
      _ = P q.1*Q q.2.1-1 := by rw [← hP,← hQ]; ring
      _ = _ := by
        rw [hv,hw,← Complex.exp_add]
        change Complex.exp (-a*(↑(T q : Real) : Complex)+ -c*(X q : Complex))-1 = E (H positive q)
        unfold E
        rw [hHabs]
        change _ = Complex.exp (-a*(↑(T q : Real) : Complex)-c*(X q : Complex))-1
        congr 2 <;> ring
  have heq : ∀ᵐ q ∂L1, (B q : Real) • E (H positive q) = F q := by
    filter_upwards [hGood,ae_mono Measure.restrict_le_self hgraph] with q hq hg
    change (B q : Real) • E (H positive q) = F q
    rw [hB,← hF q hg hq.2,Complex.real_smul,Complex.ofReal_inv]
    have hn : (↑(D q) : Complex) ≠ 0 := by exact_mod_cast (hDpos q hq.1).ne'
    field_simp
  have hE : Measurable E := by unfold E; fun_prop
  have hInt : (∫ z, E z ∂J) = ∫ q, F q ∂L1 := by
    change (∫ z, E z ∂W.map (H positive)) = _
    rw [integral_map (hHm positive).aemeasurable hE.aestronglyMeasurable]
    change (∫ q, E (H positive q) ∂L1.withDensity (fun q => (B q : ENNReal))) = _
    rw [integral_withDensity_eq_integral_smul hBm]
    apply integral_congr_ae
    exact heq
  have hcorner : (∫ q, F q ∂L0) = -a*(d : Complex)-c*(b : Complex) := by
    have hi0 : Integrable (fun q : K => (↑(q.2.2 : Real) : Complex)) L0 := by
      exact (BoundedContinuousFunction.mkOfCompact (⟨_,Complex.continuous_ofReal.comp (by fun_prop)⟩ : C(K,Complex))).integrable L0
    have hi1 : Integrable (fun q : K => (↑(1-(q.2.2 : Real)) : Complex)) L0 := by
      exact (BoundedContinuousFunction.mkOfCompact (⟨_,Complex.continuous_ofReal.comp (by fun_prop)⟩ : C(K,Complex))).integrable L0
    have he : ∀ᵐ q ∂L0, F q = -a*(↑(q.2.2 : Real) : Complex)-c*(↑(1-(q.2.2 : Real)) : Complex) := by
      filter_upwards [ae_restrict_mem hC] with q hq
      have h1 : q.1 = (⟨1,by norm_num⟩ : U) := Subtype.ext hq.1
      have h2 : q.2.1 = (⟨1,by norm_num⟩ : U) := Subtype.ext hq.2
      change (↑(q.2.2 : Real) : Complex)*G q.1 +
        (↑(1-(q.2.2 : Real)) : Complex)*P q.1*R q.2.1 = _
      rw [h1,h2,hG1,hR1,hP0]
      simp
      ring
    rw [integral_congr_ae he,integral_sub (hi0.const_mul _) (hi1.const_mul _),
      integral_const_mul,integral_const_mul]
    change -a*(∫ q, (↑(q.2.2 : Real) : Complex) ∂L0)-c*(∫ q, (↑(1-(q.2.2 : Real)) : Complex) ∂L0) = _
    have h0 := integral_ofReal (𝕜 := Complex) (μ := L0) (f := fun q : K => (q.2.2 : Real))
    have h1 := integral_ofReal (𝕜 := Complex) (μ := L0) (f := fun q : K => 1-(q.2.2 : Real))
    change (∫ q, (↑(q.2.2 : Real) : Complex) ∂L0) = (d : Complex) at h0
    change (∫ q, (↑(1-(q.2.2 : Real)) : Complex) ∂L0) = (b : Complex) at h1
    rw [h0,h1]
  rw [htransform a c P Q G R hP hQ hPV hQW]
  change Complex.exp (∫ q, F q ∂L) = Complex.exp (-a*(d : Complex)-c*(b : Complex)+∫ z, E z ∂J)
  have hh := integral_add_measure ((BoundedContinuousFunction.mkOfCompact F).integrable L0) ((BoundedContinuousFunction.mkOfCompact F).integrable L1)
  change (∫ q, F q ∂(L0 + L1)) = (∫ q, F q ∂L0)+(∫ q, F q ∂L1) at hh
  rw [← hL,hh,hcorner,← hInt]
