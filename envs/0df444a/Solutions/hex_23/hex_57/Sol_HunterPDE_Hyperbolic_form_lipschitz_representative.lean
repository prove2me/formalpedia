-- Prove2me | solution 1 for HunterPDE.Hyperbolic.form_lipschitz_representative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:30:01.386978+00:00
-- url     : https://prove2.me/submissions/39460b02-f68c-4e4a-9d66-82c53629d1fe

import Mathlib
import Definitions.hex_28.hex_ae.Def_HunterPDE_Hyperbolic_WeakTimeDeriv
import Definitions.hex_a8.hex_2e.Def_HunterPDE_Hyperbolic_H10
import Definitions.hex_9b.hex_46.Def_HunterPDE_Hyperbolic_WaveOperator
import Theorems.hex_b9.hex_aa.Thm_HunterPDE_Parabolic_h10_l2_dense_embeddings

-- ===== Common =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace HypW

/-- test functions on `(0,T)` -/
def IsTestFn (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo 0 T

lemma weak_deriv_of_ac {T : ℝ} (hT : 0 ≤ T) {y y' : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval y 0 T)
    (hd : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt y (y' t) t) (φ : ℝ → ℝ)
    (hφ : IsTestFn T φ) :
    ∫ t in Ioo 0 T, deriv φ t * y t = -∫ t in Ioo 0 T, φ t * y' t := by
  obtain ⟨hφs, -, hφt⟩ := hφ
  have hφac : AbsolutelyContinuousOnInterval φ 0 T :=
    (hφs.contDiffOn.of_le (by simp)).absolutelyContinuousOnInterval
  have key := hac.integral_mul_deriv_eq_deriv_mul hφac
  have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have := hφt h; simp at this)
  have hTT : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have := hφt h; simp at this)
  rw [h0, hTT] at key
  simp only [mul_zero, sub_zero] at key
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at key
  have hcongr : ∫ t in Ioo 0 T, deriv y t * φ t = ∫ t in Ioo 0 T, φ t * y' t := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hd] with t ht htI
    rw [(ht htI).deriv, mul_comm]
  rw [← hcongr]
  simp_rw [mul_comm (deriv φ _) (y _)]
  rw [key]
  ring

/-- The weak derivative of the primitive `y0 + ∫₀ᵗ g` is `g`. -/
lemma primitive_weak_deriv {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T))
    (y0 : ℝ) (φ : ℝ → ℝ) (hφ : IsTestFn T φ) :
    ∫ t in Ioo 0 T, deriv φ t * (y0 + ∫ s in (0:ℝ)..t, g s) = -∫ t in Ioo 0 T, φ t * g t := by
  have hu : uIcc (0:ℝ) T = Icc 0 T := uIcc_of_le hT.le
  have hgI : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hg
  have hZac : AbsolutelyContinuousOnInterval (fun t => ∫ s in (0:ℝ)..t, g s) 0 T :=
    hgI.absolutelyContinuousOnInterval_intervalIntegral (by simp [hu, hT.le])
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => y0) 0 T :=
    ((LipschitzWith.const (α := ℝ) y0).lipschitzOnWith (s := uIcc (0:ℝ) T)).absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (fun t => y0 + ∫ s in (0:ℝ)..t, g s) 0 T :=
    hconst.add hZac
  refine weak_deriv_of_ac hT.le hac ?_ φ hφ
  have h1 := hgI.ae_hasDerivAt_integral
  filter_upwards [h1] with t ht htT
  have htI : t ∈ uIcc 0 T := by rw [hu]; exact Ioo_subset_Icc_self htT
  have h0 : (0:ℝ) ∈ uIcc 0 T := by simp [hu, hT.le]
  exact (ht htI 0 h0).const_add y0

lemma test_zero_off {T : ℝ} {φ : ℝ → ℝ} (hφ : IsTestFn T φ) {t : ℝ} (ht : t ∉ Ioo 0 T) :
    φ t = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => ht (hφ.2.2 h))

lemma exists_Icc_of_compact {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : IsCompact S) (hST : S ⊆ Ioo 0 T) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < T ∧ S ⊆ Icc a b := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨T / 3, 2 * T / 3, by positivity, by linarith, by linarith, empty_subset _⟩
  · have ha : sInf S ∈ S := hS.sInf_mem hne
    have hb : sSup S ∈ S := hS.sSup_mem hne
    exact ⟨sInf S, sSup S, (hST ha).1, csInf_le hS.bddBelow hb, (hST hb).2,
      fun x hx => ⟨csInf_le hS.bddBelow hx, le_csSup hS.bddAbove hx⟩⟩

lemma primitive_test {T : ℝ} (hT : 0 < T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (hsupp : ∀ t, t ∉ Icc a b → χ t = 0)
    (hint : ∫ t, χ t = 0) :
    IsTestFn T (fun t => ∫ s in (0:ℝ)..t, χ s) ∧
      deriv (fun t => ∫ s in (0:ℝ)..t, χ s) = χ := by
  have hderiv : ∀ x, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, χ s) (χ x) x := fun x =>
    (hχ.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hd : deriv (fun t => ∫ s in (0:ℝ)..t, χ s) = χ := funext fun x => (hderiv x).deriv
  have hz : ∀ t, t ∉ Icc a b → ∫ s in (0:ℝ)..t, χ s = 0 := by
    intro t ht
    rcases lt_or_ge t a with hta | hta
    · have : ∀ s ∈ uIcc (0:ℝ) t, χ s = 0 := by
        intro s hs
        apply hsupp
        intro hsI
        have : s ≤ max 0 t := hs.2
        have := max_lt ha hta
        linarith [hsI.1]
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) this]
      simp
    · have htb : b < t := by
        by_contra hh
        exact ht ⟨hta, not_lt.mp hh⟩
      have h0t : 0 ≤ t := by linarith
      have hcompl : ∀ x, x ∉ Ioc 0 t → χ x = 0 := by
        intro x hx
        apply hsupp
        intro hxI
        exact hx ⟨ha.trans_le hxI.1, hxI.2.trans htb.le⟩
      rw [intervalIntegral.integral_of_le h0t, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      exact hint
  refine ⟨⟨?_, ?_, ?_⟩, hd⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hderiv x).differentiableAt, by rw [hd]; exact hχ⟩
  · exact HasCompactSupport.intro isCompact_Icc hz
  · have : tsupport (fun t => ∫ s in (0:ℝ)..t, χ s) ⊆ Icc a b :=
      closure_minimal (fun t ht => by_contra fun h => ht (hz t h)) isClosed_Icc
    exact this.trans fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩

lemma exists_unit_test {T : ℝ} (hT : 0 < T) :
    ∃ φ0 : ℝ → ℝ, IsTestFn T φ0 ∧ ∫ t, φ0 t = 1 := by
  let b : ContDiffBump (T / 2 : ℝ) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  have hI : 0 < ∫ t, b t := b.integral_pos
  refine ⟨fun t => (∫ s, b s)⁻¹ * b t, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_const.mul b.contDiff
  · exact b.hasCompactSupport.mul_left
  · have h1 : tsupport (fun t => (∫ s, b s)⁻¹ * b t) ⊆ tsupport b :=
      closure_mono (Function.support_mul_subset_right (fun _ => (∫ s, b s)⁻¹) b)
    refine h1.trans ?_
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    have : b.rOut = T / 4 := rfl
    rw [this] at hx
    constructor <;> linarith [hx.1, hx.2]
  · simp only
    rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

lemma test_mul_int {T : ℝ} {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) : IntegrableOn (fun t => φ t * f t) (Ioo 0 T) := by
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφs
  exact Integrable.bdd_mul hf hφc.aestronglyMeasurable (Filter.Eventually.of_forall hC)

lemma dbr_core {T : ℝ} (hT : 0 < T) {k : ℝ → ℝ} (hk : IntegrableOn k (Ioo 0 T))
    (h : ∀ φ, IsTestFn T φ → ∫ t in Ioo 0 T, deriv φ t * k t = 0) :
    ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), k t = C := by
  obtain ⟨φ0, hφ0, hφ0I⟩ := exists_unit_test hT
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ t in Ioo 0 T, φ0 t * k t := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  have hmem : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  have hloc : LocallyIntegrableOn (fun t => k t - C) (Ioo 0 T) (volume.restrict (Ioo 0 T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
    exact (hk.sub (integrable_const C)).locallyIntegrable.locallyIntegrableOn _
  have hz := (isOpen_Ioo).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [hz, hmem] with t ht1 ht2
    have := ht1 ht2
    linarith
  · intro g hgs hgc hgt
    have hgT : IsTestFn T g := ⟨hgs, hgc, hgt⟩
    -- the primitive of `g - (∫ g) φ0`
    obtain ⟨a, b, ha, hab, hb, hsub⟩ := exists_Icc_of_compact hT (hgc.isCompact.union hφ0.2.1.isCompact)
      (union_subset hgt hφ0.2.2)
    have hgi : Integrable g := hgs.continuous.integrable_of_hasCompactSupport hgc
    have hφi : Integrable φ0 := hφ0.1.continuous.integrable_of_hasCompactSupport hφ0.2.1
    obtain ⟨I, hI⟩ : ∃ I, I = ∫ t, g t := ⟨_, rfl⟩
    have hχs : ∀ t, t ∉ Icc a b → g t - I * φ0 t = 0 := by
      intro t ht
      have h1 : t ∉ tsupport g := fun h' => ht (hsub (Or.inl h'))
      have h2 : t ∉ tsupport φ0 := fun h' => ht (hsub (Or.inr h'))
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
      ring
    have hχint : ∫ t, (g t - I * φ0 t) = 0 := by
      rw [integral_sub hgi (hφi.const_mul I), integral_const_mul, hφ0I, ← hI]
      ring
    obtain ⟨hX, hXd⟩ := primitive_test hT (χ := fun t => g t - I * φ0 t)
      (hgs.sub (contDiff_const.mul hφ0.1)) ha hab hb hχs hχint
    have hkey := h _ hX
    rw [hXd] at hkey
    have e1 : IntegrableOn (fun t => g t * k t) (Ioo 0 T) := test_mul_int hgs.continuous hgc hk
    have e2 : IntegrableOn (fun t => φ0 t * k t) (Ioo 0 T) :=
      test_mul_int hφ0.1.continuous hφ0.2.1 hk
    have e3 : ∫ t in Ioo 0 T, (g t - I * φ0 t) * k t =
        (∫ t in Ioo 0 T, g t * k t) - I * ∫ t in Ioo 0 T, φ0 t * k t := by
      rw [← integral_const_mul, ← integral_sub e1 (e2.const_mul I)]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      ring
    rw [e3] at hkey
    have e4 : ∫ t in Ioo 0 T, g t = I := by
      rw [hI]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        test_zero_off hgT ht
    have e5 : ∫ x, g x • (k x - C) ∂(volume.restrict (Ioo 0 T)) =
        (∫ t in Ioo 0 T, g t * k t) - C * ∫ t in Ioo 0 T, g t := by
      have hg1 : IntegrableOn g (Ioo 0 T) := hgi.integrableOn
      rw [← integral_const_mul, ← integral_sub e1 (hg1.const_mul C)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [smul_eq_mul]
      ring
    rw [e5, e4]
    rw [← hC] at hkey
    linarith

theorem dbr_scalar {T : ℝ} (hT : 0 < T) {h w : ℝ → ℝ} (hh : IntegrableOn h (Ioo 0 T))
    (hw : IntegrableOn w (Ioo 0 T))
    (hweak : ∀ φ, IsTestFn T φ →
      ∫ t in Ioo 0 T, deriv φ t * h t = -∫ t in Ioo 0 T, φ t * w t) :
    ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), h t = C + ∫ s in (0:ℝ)..t, w s := by
  have hwI : IntervalIntegrable w volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hw
  have hYc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, w s) (Icc 0 T) := by
    have hI : IntegrableOn w (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact (integrableOn_Icc_iff_integrableOn_Ioc).2 ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hw)
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hI
    rwa [uIcc_of_le hT.le] at this
  have hYi : IntegrableOn (fun t => ∫ s in (0:ℝ)..t, w s) (Ioo 0 T) :=
    (hYc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := dbr_core hT (k := fun t => h t - ∫ s in (0:ℝ)..t, w s) (hh.sub hYi) (by
    intro φ hφ
    have hd : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
    have hdc : HasCompactSupport (deriv φ) := hφ.2.1.deriv
    have e1 := test_mul_int hd hdc hh
    have e2 := test_mul_int hd hdc hYi
    have e3 := primitive_weak_deriv hT hw 0 φ hφ
    simp only [zero_add] at e3
    have e4 : ∫ t in Ioo 0 T, deriv φ t * (h t - ∫ s in (0:ℝ)..t, w s) =
        (∫ t in Ioo 0 T, deriv φ t * h t) - ∫ t in Ioo 0 T, deriv φ t * ∫ s in (0:ℝ)..t, w s := by
      rw [← integral_sub e1 e2]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      ring
    rw [e4, e3, hweak φ hφ]
    ring)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t ht
  linarith



/-- A continuous function on `[0,T]` with weak derivative `w ∈ L¹` satisfies the fundamental theorem of calculus. -/
theorem ftc_of_weak {T : ℝ} (hT : 0 < T) {h w : ℝ → ℝ} (hhc : ContinuousOn h (Icc 0 T))
    (hw : IntegrableOn w (Ioo 0 T))
    (hweak : ∀ φ, IsTestFn T φ →
      ∫ t in Ioo 0 T, deriv φ t * h t = -∫ t in Ioo 0 T, φ t * w t) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, h t - h s = ∫ r in s..t, w r := by
  have hhI : IntegrableOn h (Ioo 0 T) := (hhc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := dbr_scalar hT hhI hw hweak
  have hI : IntegrableOn w (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).2 ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hw)
  have hYc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, w s) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hI
    rwa [uIcc_of_le hT.le] at this
  have hEq : EqOn h (fun t => C + ∫ s in (0:ℝ)..t, w s) (Icc 0 T) := by
    have h1 : EqOn h (fun t => C + ∫ s in (0:ℝ)..t, w s) (Ioo 0 T) :=
      Measure.eqOn_open_of_ae_eq hC isOpen_Ioo (hhc.mono Ioo_subset_Icc_self)
        ((continuousOn_const.add hYc).mono Ioo_subset_Icc_self)
    exact h1.of_subset_closure hhc (continuousOn_const.add hYc) Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
  intro s hs t ht
  have hsI : IntervalIntegrable w volume 0 s := by
    refine (hI.mono_set ?_).intervalIntegrable
    rw [uIcc_of_le hT.le]; intro x hx
    rw [uIcc_of_le hs.1] at hx; exact ⟨hx.1, hx.2.trans hs.2⟩
  have htI : IntervalIntegrable w volume 0 t := by
    refine (hI.mono_set ?_).intervalIntegrable
    rw [uIcc_of_le hT.le]; intro x hx
    rw [uIcc_of_le ht.1] at hx; exact ⟨hx.1, hx.2.trans ht.2⟩
  rw [hEq ht, hEq hs, ← intervalIntegral.integral_interval_sub_left htI hsI]
  ring


/-! ## Vector-valued weak derivatives (the `HasWeakTimeDeriv` of the mission) -/

open HunterPDE.Hyperbolic

section vec
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma smul_integrableOn {T : ℝ} {Φ : ℝ → X} (hΦ : LocallyIntegrableOn Φ (Ioo 0 T))
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hφt : tsupport φ ⊆ Ioo 0 T) :
    IntegrableOn (fun t => φ t • Φ t) (Ioo 0 T) := by
  have hK : IntegrableOn Φ (tsupport φ) := hΦ.integrableOn_compact_subset hφt hφs.isCompact
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφs
  have h1 : IntegrableOn (fun t => φ t • Φ t) (tsupport φ) :=
    hK.bdd_smul C hφc.aestronglyMeasurable.restrict (Eventually.of_forall hC)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioo fun t ht => ?_
  rw [image_eq_zero_of_notMem_tsupport ht.2, zero_smul]

lemma hwd_congr {T : ℝ} {u u' w w' : ℝ → X} (h : HasWeakTimeDeriv T u w)
    (hu : u =ᵐ[volume.restrict (Ioo 0 T)] u') (hw : w =ᵐ[volume.restrict (Ioo 0 T)] w') :
    HasWeakTimeDeriv T u' w' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.congr hu, h2.congr hw, fun φ hφ hφs hφt => ?_⟩
  have e1 : ∫ t in Ioo 0 T, deriv φ t • u t = ∫ t in Ioo 0 T, deriv φ t • u' t :=
    integral_congr_ae (hu.mono fun t ht => by simp only [ht])
  have e2 : ∫ t in Ioo 0 T, φ t • w t = ∫ t in Ioo 0 T, φ t • w' t :=
    integral_congr_ae (hw.mono fun t ht => by simp only [ht])
  rw [← e1, ← e2]; exact h3 φ hφ hφs hφt

variable [CompleteSpace X]

/-- A weak derivative composed with a continuous linear functional. -/
lemma hwd_comp {T : ℝ} {u w : ℝ → X} (h : HasWeakTimeDeriv T u w) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y) :
    HasWeakTimeDeriv T (fun t => L (u t)) (fun t => L (w t)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun φ hφ hφs hφt => ?_⟩
  · intro x hx
    obtain ⟨s, hs, hi⟩ := h1 x hx
    exact ⟨s, hs, L.integrable_comp hi⟩
  · intro x hx
    obtain ⟨s, hs, hi⟩ := h2 x hx
    exact ⟨s, hs, L.integrable_comp hi⟩
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hdc : HasCompactSupport (deriv φ) := hφs.deriv
  have hdt : tsupport (deriv φ) ⊆ Ioo 0 T := (tsupport_deriv_subset).trans hφt
  have i1 := smul_integrableOn h1 hd hdc hdt
  have i2 := smul_integrableOn h2 hφ.continuous hφs hφt
  have e := h3 φ hφ hφs hφt
  have e1 : ∫ t in Ioo 0 T, deriv φ t • L (u t) = L (∫ t in Ioo 0 T, deriv φ t • u t) := by
    rw [← L.integral_comp_comm i1]; simp only [map_smul]
  have e2 : ∫ t in Ioo 0 T, φ t • L (w t) = L (∫ t in Ioo 0 T, φ t • w t) := by
    rw [← L.integral_comp_comm i2]; simp only [map_smul]
  rw [e1, e2, e, map_neg]

lemma hwd_scalar {T : ℝ} {u w : ℝ → X} (h : HasWeakTimeDeriv T u w) (L : X →L[ℝ] ℝ) :
    ∀ φ, IsTestFn T φ → ∫ t in Ioo 0 T, deriv φ t * L (u t) = -∫ t in Ioo 0 T, φ t * L (w t) := by
  intro φ hφ
  have := (hwd_comp h L).2.2 φ hφ.1 hφ.2.1 hφ.2.2
  simpa only [smul_eq_mul] using this

/-- Two functions continuous on `[0,T]` that agree a.e. on `(0,T)` agree on `[0,T]`. -/
lemma eqOn_Icc_of_ae {T : ℝ} (hT : 0 < T) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : ℝ → Y} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (h : f =ᵐ[volume.restrict (Ioo 0 T)] g) : EqOn f g (Icc 0 T) := by
  have h1 : EqOn f g (Ioo 0 T) :=
    Measure.eqOn_open_of_ae_eq h isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
      (hg.mono Ioo_subset_Icc_self)
  exact h1.of_subset_closure hf hg Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])

/-- Fundamental theorem of calculus for a continuous function with an integrable weak
derivative. -/
theorem ftc_vec {T : ℝ} (hT : 0 < T) {u w : ℝ → X} (h : HasWeakTimeDeriv T u w)
    (huc : ContinuousOn u (Icc 0 T)) (hw : IntegrableOn w (Ioo 0 T)) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, u t - u s = ∫ r in s..t, w r := by
  intro s hs t ht
  have hI : IntegrableOn w (uIcc s t) := by
    refine ((integrableOn_Icc_iff_integrableOn_Ioc).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hw)).mono_set ?_
    intro x hx
    rcases le_total s t with hst | hst
    · rw [uIcc_of_le hst] at hx; exact ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
    · rw [uIcc_of_ge hst] at hx; exact ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩
  have hII : IntervalIntegrable w volume s t := hI.intervalIntegrable
  rw [← sub_eq_zero]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L => ?_
  have hsc := ftc_of_weak hT (h := fun t => L (u t)) (w := fun t => L (w t))
    (L.continuous.comp_continuousOn huc) (L.integrable_comp hw) (hwd_scalar h L) s hs t ht
  rw [map_sub, map_sub, hsc, L.intervalIntegral_comp_comm hII, sub_self]

end vec

/-! ## Grönwall -/

theorem gronwall_int {T D c : ℝ} (hc : 0 ≤ c) {N : ℝ → ℝ} (hN : ContinuousOn N (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, N t ≤ D + c * ∫ s in (0:ℝ)..t, N s) :
    ∀ t ∈ Icc 0 T, N t ≤ D * Real.exp (c * t) := by
  intro t ht
  set G : ℝ → ℝ := fun x => D + c * ∫ s in (0:ℝ)..x, N s with hG
  have hNi : IntegrableOn N (Icc 0 T) := hN.integrableOn_Icc
  have hGc : ContinuousOn G (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := N) (a := 0) (b := T)
      (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact hNi)
    rw [uIcc_of_le (ht.1.trans ht.2)] at this
    exact continuousOn_const.add (this.const_smul c)
  have hder : ∀ x ∈ Ico 0 T, HasDerivWithinAt G (c * N x) (Ici x) x := by
    intro x hx
    have hcw : ContinuousWithinAt N (Icc x T) x :=
      (hN x ⟨hx.1, hx.2.le⟩).mono (Icc_subset_Icc hx.1 le_rfl)
    have hint : IntervalIntegrable N volume 0 x :=
      (hNi.mono_set (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter N (𝓝[>] x) volume := by
      refine ⟨Ioo x T, Ioo_mem_nhdsGT hx.2, ?_⟩
      exact (hN.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hx.1 le_rfl))).aestronglyMeasurable
        measurableSet_Ioo
    have hcw' : ContinuousWithinAt N (Ioi x) x := by
      refine (hcw.mono_of_mem_nhdsWithin ?_)
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      exact ⟨hy.1.le, hy.2.le⟩
    have h2 : HasDerivWithinAt (fun x => ∫ s in (0:ℝ)..x, N s) (N x) (Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right (s := Ici x) (t := Ioi x) hint hmeas hcw'
    exact (h2.const_mul c).const_add D
  have hbound : ∀ x ∈ Ico 0 T, c * N x ≤ c * G x + 0 := by
    intro x hx
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (hb x ⟨hx.1, hx.2.le⟩) hc
  have hG0 : G 0 ≤ D := by simp [hG]
  have := le_gronwallBound_of_liminf_deriv_right_le hGc
    (fun x hx r hr => (hder x hx).liminf_right_slope_le hr) hG0 hbound t ht
  rw [gronwallBound_ε0, sub_zero] at this
  exact (hb t ht).trans this

end HypW

-- ===== Bound =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

/-- `(∫₀ᵗ g)² ≤ t ∫₀ᵗ g²`. -/
lemma sq_intervalIntegral_le {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t) (hg2 : IntervalIntegrable (fun s => g s ^ 2) volume 0 t) :
    (∫ s in (0:ℝ)..t, g s) ^ 2 ≤ t * ∫ s in (0:ℝ)..t, g s ^ 2 := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  set m := (∫ s in (0:ℝ)..t, g s) / t
  have h0 : 0 ≤ ∫ s in (0:ℝ)..t, (g s - m) ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun s _ => sq_nonneg _)
  have e : ∫ s in (0:ℝ)..t, (g s - m) ^ 2 =
      (∫ s in (0:ℝ)..t, g s ^ 2) - 2 * m * (∫ s in (0:ℝ)..t, g s) + t * m ^ 2 := by
    have : ∀ s, (g s - m) ^ 2 = g s ^ 2 - 2 * m * g s + m ^ 2 := fun s => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
  rw [e] at h0
  have hm : m * t = ∫ s in (0:ℝ)..t, g s := by simp only [m]; field_simp
  rw [← hm] at h0 ⊢
  nlinarith [h0]

lemma ae_Icc_of_ae_Ioo {T t : ℝ} (htT : t ≤ T) {p : ℝ → Prop}
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), p s) : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), p s := by
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), p s :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) h
  rwa [← ae_restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]

lemma intervalIntegrable_of_Ioo {T t : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T)) : IntervalIntegrable g volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have : IntegrableOn g (Ioc 0 T) := (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hg
  exact this.mono_set (Ioc_subset_Ioc_right ht.2)

lemma intervalIntegrable_of_contOn {T t : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) : IntervalIntegrable g volume 0 t :=
  (hg.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable

section bound
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem energy_bound (ι : V →L[ℝ] H) {T : ℝ} (hT : 0 < T)
    (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {M θ lam : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (ub u : ℝ → V) (vb u_t f : ℝ → H)
    (hubc : ContinuousOn ub (Icc 0 T)) (hvbc : ContinuousOn vb (Icc 0 T))
    (hub : ub =ᵐ[volume.restrict (Ioo 0 T)] u) (hvb : vb =ᵐ[volume.restrict (Ioo 0 T)] u_t)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hint : IntegrableOn (fun s => 2 * inner ℝ (f s) (u_t s) + A' s (u s) (u s)) (Ioo 0 T))
    (hftc : ∀ t ∈ Icc 0 T, ι (ub t) = ι (ub 0) + ∫ s in (0:ℝ)..t, vb s)
    (hE : ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + A t (ub t) (ub t) = ‖vb 0‖ ^ 2 + A 0 (ub 0) (ub 0) +
        ∫ s in (0:ℝ)..t, (2 * inner ℝ (f s) (u_t s) + A' s (u s) (u s))) :
    ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 ≤
      (‖vb 0‖ ^ 2 + (M + 2 * |lam| * ‖ι‖ ^ 2) * ‖ub 0‖ ^ 2 + ∫ s in Ioo 0 T, ‖f s‖ ^ 2) *
        Real.exp ((1 + 2 * |lam| * T + M / θ) * t) := by
  set N : ℝ → ℝ := fun t => ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 with hN
  have hNc : ContinuousOn N (Icc 0 T) :=
    ((continuous_norm.comp_continuousOn hvbc).pow 2).add
      (continuousOn_const.mul ((continuous_norm.comp_continuousOn hubc).pow 2))
  have hc0 : 0 ≤ 1 + 2 * |lam| * T + M / θ := by
    have := div_nonneg hM hθ.le; have := abs_nonneg lam; nlinarith
  refine gronwall_int hc0 hNc ?_
  intro t ht
  have hT0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hfi : IntegrableOn (fun s => ‖f s‖ ^ 2) (Ioo 0 T) := hf.norm.integrable_sq
  have hNi := intervalIntegrable_of_contOn ht hNc
  have hvbi : IntervalIntegrable (fun s => ‖vb s‖ ^ 2) volume 0 t :=
    intervalIntegrable_of_contOn ht ((continuous_norm.comp_continuousOn hvbc).pow 2)
  have hvbi1 : IntervalIntegrable (fun s => ‖vb s‖) volume 0 t :=
    intervalIntegrable_of_contOn ht (continuous_norm.comp_continuousOn hvbc)
  have hubi : IntervalIntegrable (fun s => ‖ub s‖ ^ 2) volume 0 t :=
    intervalIntegrable_of_contOn ht ((continuous_norm.comp_continuousOn hubc).pow 2)
  -- (1) the integral term
  have hI : ∫ s in (0:ℝ)..t, (2 * inner ℝ (f s) (u_t s) + A' s (u s) (u s)) ≤
      (∫ s in Ioo 0 T, ‖f s‖ ^ 2) + (1 + M / θ) * ∫ s in (0:ℝ)..t, N s := by
    have h1 : ∫ s in (0:ℝ)..t, (2 * inner ℝ (f s) (u_t s) + A' s (u s) (u s)) ≤
        ∫ s in (0:ℝ)..t, (‖f s‖ ^ 2 + (1 + M / θ) * N s) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1 (intervalIntegrable_of_Ioo ht hint)
        ((intervalIntegrable_of_Ioo ht hfi).add (hNi.const_mul _)) ?_
      have hm : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), s ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
      filter_upwards [ae_Icc_of_ae_Ioo ht.2 hub, ae_Icc_of_ae_Ioo ht.2 hvb, hm] with s h1 h2 h3
      have hsT : s ∈ Icc 0 T := ⟨h3.1, h3.2.trans ht.2⟩
      have ha := hA'M s hsT (u s) (u s)
      have hin : inner ℝ (f s) (u_t s) ≤ ‖f s‖ * ‖u_t s‖ := real_inner_le_norm _ _
      rw [← h1] at ha ⊢; rw [← h2] at hin ⊢
      have hN' : N s = ‖vb s‖ ^ 2 + θ * ‖ub s‖ ^ 2 := rfl
      rw [hN']
      have e1 : M * ‖ub s‖ ^ 2 = (M / θ) * (θ * ‖ub s‖ ^ 2) := by field_simp
      have hMθ : 0 ≤ M / θ := div_nonneg hM hθ.le
      have : A' s (ub s) (ub s) ≤ M * ‖ub s‖ ^ 2 := by
        have := (abs_le.1 ha).2; nlinarith
      nlinarith [sq_nonneg (‖f s‖ - ‖vb s‖), sq_nonneg ‖vb s‖, mul_nonneg hMθ (sq_nonneg ‖vb s‖),
        mul_nonneg hθ.le (sq_nonneg ‖ub s‖)]
    have h2 : ∫ s in (0:ℝ)..t, (‖f s‖ ^ 2 + (1 + M / θ) * N s) =
        (∫ s in (0:ℝ)..t, ‖f s‖ ^ 2) + (1 + M / θ) * ∫ s in (0:ℝ)..t, N s := by
      rw [intervalIntegral.integral_add (intervalIntegrable_of_Ioo ht hfi) (hNi.const_mul _),
        intervalIntegral.integral_const_mul]
    have h3 : ∫ s in (0:ℝ)..t, ‖f s‖ ^ 2 ≤ ∫ s in Ioo 0 T, ‖f s‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Ioc_eq_integral_Ioo' (by simp) ]
      · refine setIntegral_mono_set ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hfi)
          (Eventually.of_forall fun s => sq_nonneg _) ?_
        exact (Ioc_subset_Ioc_right ht.2).eventuallyLE
    linarith
  -- (2) the lower-order term
  have hιub : ‖ι (ub t)‖ ^ 2 ≤ 2 * ‖ι‖ ^ 2 * ‖ub 0‖ ^ 2 + 2 * T * ∫ s in (0:ℝ)..t, N s := by
    have e := hftc t ht
    have h1 : ‖ι (ub t)‖ ≤ ‖ι‖ * ‖ub 0‖ + ∫ s in (0:ℝ)..t, ‖vb s‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (ι.le_opNorm _) ?_)
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have h2 := sq_intervalIntegral_le ht.1 hvbi1 hvbi
    have h3 : ∫ s in (0:ℝ)..t, ‖vb s‖ ^ 2 ≤ ∫ s in (0:ℝ)..t, N s := by
      refine intervalIntegral.integral_mono_on ht.1 hvbi hNi fun s _ => ?_
      have := mul_nonneg hθ.le (sq_nonneg ‖ub s‖); simp only [hN]; linarith
    have h4 : 0 ≤ ∫ s in (0:ℝ)..t, ‖vb s‖ :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => norm_nonneg _
    have h5 : 0 ≤ ∫ s in (0:ℝ)..t, ‖vb s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => sq_nonneg _
    have h6 : 0 ≤ ‖ι‖ * ‖ub 0‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h7 : ‖ι (ub t)‖ ^ 2 ≤ (‖ι‖ * ‖ub 0‖ + ∫ s in (0:ℝ)..t, ‖vb s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖ι‖ * ‖ub 0‖ - ∫ s in (0:ℝ)..t, ‖vb s‖), ht.2, ht.1]
  -- (3) assemble
  have hco := hcoer t ht (ub t)
  have hE' := hE t ht
  have hA0 : A 0 (ub 0) (ub 0) ≤ M * ‖ub 0‖ ^ 2 := by
    have := (abs_le.1 (hAM 0 hT0 (ub 0) (ub 0))).2; nlinarith
  have hlam : lam * ‖ι (ub t)‖ ^ 2 ≤ |lam| * ‖ι (ub t)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hlam2 : |lam| * ‖ι (ub t)‖ ^ 2 ≤
      |lam| * (2 * ‖ι‖ ^ 2 * ‖ub 0‖ ^ 2 + 2 * T * ∫ s in (0:ℝ)..t, N s) :=
    mul_le_mul_of_nonneg_left hιub (abs_nonneg _)
  show ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 ≤ _
  nlinarith

end bound

section est
variable {V H D : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H] [NormedAddCommGroup D]

lemma sup_eLpNorm_bounds {T : ℝ} (hT : 0 < T) (ub : ℝ → V) (vb : ℝ → H) (z : ℝ → D) (f : ℝ → H)
    {B θ K M : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 T, ‖vb t‖ ^ 2 + θ * ‖ub t‖ ^ 2 ≤ B)
    (hz : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖z t‖ ≤ K * ‖f t‖ + M * ‖ub t‖)
    (hzm : AEStronglyMeasurable z (volume.restrict (Ioo 0 T)))
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    eLpNorm ub ⊤ (volume.restrict (Ioo 0 T)) + eLpNorm vb ⊤ (volume.restrict (Ioo 0 T)) +
        eLpNorm z 2 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (Real.sqrt B / Real.sqrt θ + Real.sqrt B +
          Real.sqrt T * (M * (Real.sqrt B / Real.sqrt θ))) +
        ENNReal.ofReal K * eLpNorm f 2 (volume.restrict (Ioo 0 T)) := by
  set μ := volume.restrict (Ioo (0:ℝ) T)
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have hub : ∀ t ∈ Icc 0 T, ‖ub t‖ ≤ Real.sqrt B / Real.sqrt θ := by
    intro t ht
    have h1 := hbound t ht
    rw [le_div_iff₀ hsθ, ← Real.sqrt_sq (norm_nonneg (ub t)), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖vb t‖])
  have hvb : ∀ t ∈ Icc 0 T, ‖vb t‖ ≤ Real.sqrt B := by
    intro t ht
    have h1 := hbound t ht
    rw [← Real.sqrt_sq (norm_nonneg (vb t))]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hθ.le (sq_nonneg ‖ub t‖)])
  have e1 : eLpNorm ub ⊤ μ ≤ ENNReal.ofReal (Real.sqrt B / Real.sqrt θ) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (hmem.mono fun t ht => hub t (Ioo_subset_Icc_self ht))
  have e2 : eLpNorm vb ⊤ μ ≤ ENNReal.ofReal (Real.sqrt B) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (hmem.mono fun t ht => hvb t (Ioo_subset_Icc_self ht))
  set c1 := M * (Real.sqrt B / Real.sqrt θ)
  have e3 : eLpNorm z 2 μ ≤ eLpNorm (fun t => K * ‖f t‖ + c1) 2 μ := by
    refine eLpNorm_mono_ae_real ?_
    filter_upwards [hz, hmem] with t h1 h2
    exact h1.trans (by gcongr; exact mul_le_mul_of_nonneg_left (hub t (Ioo_subset_Icc_self h2)) hM)
  have e4 : eLpNorm (fun t => K * ‖f t‖ + c1) 2 μ ≤
      eLpNorm (fun t => K * ‖f t‖) 2 μ + eLpNorm (fun _ => c1) 2 μ :=
    eLpNorm_add_le (hf.aestronglyMeasurable.norm.const_mul K) aestronglyMeasurable_const
      (by norm_num)
  have e5 : eLpNorm (fun t => K * ‖f t‖) 2 μ = ENNReal.ofReal K * eLpNorm f 2 μ := by
    have : (fun t => K * ‖f t‖) = K • (fun t => ‖f t‖) := rfl
    rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hK]
  have e6 : eLpNorm (fun _ : ℝ => c1) 2 μ ≤ ENNReal.ofReal (Real.sqrt T * c1) := by
    have hc1 : 0 ≤ c1 := by positivity
    have := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) (f := fun _ : ℝ => c1) (C := c1)
      (Eventually.of_forall fun t => by simp [abs_of_nonneg hc1])
    refine this.trans (le_of_eq ?_)
    have hμ : μ univ = ENNReal.ofReal T := by
      simp [μ, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioo]
    rw [hμ, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hT.le (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow, one_div]
  calc eLpNorm ub ⊤ μ + eLpNorm vb ⊤ μ + eLpNorm z 2 μ
      ≤ ENNReal.ofReal (Real.sqrt B / Real.sqrt θ) + ENNReal.ofReal (Real.sqrt B) +
          (ENNReal.ofReal K * eLpNorm f 2 μ + ENNReal.ofReal (Real.sqrt T * c1)) := by
        gcongr
        exact e3.trans (e4.trans (by rw [e5]; gcongr))
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        ring

end est

end HypW

-- ===== H10Inst =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypMain
open HunterPDE.Hyperbolic HypW

section abs
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The embedding `ℋ → 𝒱'`, `h ↦ (v ↦ (h, ι v))`, as a continuous linear map. -/
noncomputable def jL (ι : V →L[ℝ] H) : H →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip ι).comp (innerSL ℝ)

lemma jL_apply (ι : V →L[ℝ] H) (h : H) : jL ι h = (innerSL ℝ h).comp ι := rfl

lemma jL_injective (ι : V →L[ℝ] H) (hd : DenseRange ι) : Function.Injective (jL ι) := by
  intro a b hab
  rw [← sub_eq_zero]
  have h1 : ∀ v, inner ℝ (a - b) (ι v) = 0 := by
    intro v
    have := congrArg (fun L => L v) hab
    simp only [jL_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at this
    rw [inner_sub_left, this, sub_self]
  have h2 : ∀ x, inner ℝ (a - b) x = 0 := by
    intro x
    refine hd.induction_on x ?_ h1
    exact isClosed_eq ((innerSL ℝ (a - b)).continuous) continuous_const
  exact inner_self_eq_zero.1 (h2 _)

end abs

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

noncomputable instance (priority := high) fEMS : MeasureSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
noncomputable instance (priority := high) fH10NACG : NormedAddCommGroup (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fH10SACG : SeminormedAddCommGroup (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fH10IPS : InnerProductSpace ℝ (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fH10NS : NormedSpace ℝ (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fH10Mod : Module ℝ (H10 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1NACG : NormedAddCommGroup (Hm1 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1SACG : SeminormedAddCommGroup (Hm1 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1NS : NormedSpace ℝ (Hm1 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1Mod : Module ℝ (Hm1 n Ω) := inferInstance
noncomputable instance (priority := high) fHm1CS : CompleteSpace (Hm1 n Ω) := inferInstance

instance instCS : CompleteSpace (H10 n Ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

instance instSepJet : TopologicalSpace.SeparableSpace (Jet n) := by
  have : ProperSpace (Jet n) := FiniteDimensional.proper ℝ _
  infer_instance

instance instSep : TopologicalSpace.SeparableSpace (H10 n Ω) := by
  have : SecondCountableTopology (JetL2 n Ω) := inferInstance
  infer_instance

lemma toL2_injective (hΩ : IsOpen Ω) : Function.Injective (toL2 n Ω) :=
  (HunterPDE.Parabolic.h10_l2_dense_embeddings hΩ).1

lemma toL2_dense (hΩ : IsOpen Ω) : DenseRange (toL2 n Ω) :=
  (HunterPDE.Parabolic.h10_l2_dense_embeddings hΩ).2.1


/-- Pointwise-in-`v` a.e. identities upgrade to a.e. identities of functionals (separable `V`). -/
lemma ae_eq_dual_of_forall {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace.SeparableSpace V] {μ : Measure ℝ} {L₁ L₂ : ℝ → StrongDual ℝ V}
    (h : ∀ v, ∀ᵐ t ∂μ, L₁ t v = L₂ t v) : ∀ᵐ t ∂μ, L₁ t = L₂ t := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  have hall : ∀ᵐ t ∂μ, ∀ v ∈ D, L₁ t v = L₂ t v := (ae_ball_iff hDc).2 fun v _ => h v
  filter_upwards [hall] with t ht
  ext v
  have hcl : IsClosed {v : V | L₁ t v = L₂ t v} := isClosed_eq (L₁ t).continuous (L₂ t).continuous
  have : closure D ⊆ {v : V | L₁ t v = L₂ t v} := closure_minimal (fun v hv => ht v hv) hcl
  exact this (hDd.closure_eq ▸ mem_univ v)

end HypMain

-- ===== FormA =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace HypA
open HunterPDE.Hyperbolic HypW HypMain

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-! ## Components of `H¹₀` elements -/

noncomputable def pdCLM (n : ℕ) (j : Fin n) : Jet n →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin n)))

noncomputable def pdL (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    H10 n Ω →L[ℝ] L2 n Ω :=
  ((pdCLM n j).compLpL 2 (volume.restrict Ω)).comp (H10 n Ω).subtypeL

lemma pdL_ae (j : Fin n) (u : H10 n Ω) :
    (pdL n Ω j u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] pd u j := by
  have := (pdCLM n j).coeFn_compLp (μ := volume.restrict Ω) (p := 2) (u : JetL2 n Ω)
  filter_upwards [this] with x hx
  exact hx

lemma val_ae (u : H10 n Ω) :
    (toL2 n Ω u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] val u := by
  have := (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))).coeFn_compLp
    (μ := volume.restrict Ω) (p := 2) (u : JetL2 n Ω)
  filter_upwards [this] with x hx
  exact hx

lemma val_memLp (u : H10 n Ω) : MemLp (val u) 2 (volume.restrict Ω) :=
  (Lp.memLp (toL2 n Ω u)).ae_eq (val_ae u)

lemma pd_memLp (u : H10 n Ω) (j : Fin n) : MemLp (pd u j) 2 (volume.restrict Ω) :=
  (Lp.memLp (pdL n Ω j u)).ae_eq (pdL_ae j u)

lemma val_add (u₁ u₂ : H10 n Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), val (u₁ + u₂) x = val u₁ x + val u₂ x := by
  have h := Lp.coeFn_add (toL2 n Ω u₁) (toL2 n Ω u₂)
  filter_upwards [val_ae (u₁ + u₂), val_ae u₁, val_ae u₂, h] with x h0 h1 h2 h3
  rw [← h0, ← h1, ← h2, map_add, h3, Pi.add_apply]

lemma pd_add (u₁ u₂ : H10 n Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), ∀ j, pd (u₁ + u₂) j x = pd u₁ j x + pd u₂ j x := by
  rw [ae_all_iff]
  intro j
  have h := Lp.coeFn_add (pdL n Ω j u₁) (pdL n Ω j u₂)
  filter_upwards [pdL_ae j (u₁ + u₂), pdL_ae j u₁, pdL_ae j u₂, h] with x h0 h1 h2 h3
  rw [← h0, ← h1, ← h2, map_add, h3, Pi.add_apply]

lemma val_smul (c : ℝ) (u : H10 n Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), val (c • u) x = c * val u x := by
  have h := Lp.coeFn_smul c (toL2 n Ω u)
  filter_upwards [val_ae (c • u), val_ae u, h] with x h0 h1 h3
  rw [← h0, ← h1, map_smul, h3, Pi.smul_apply, smul_eq_mul]

lemma pd_smul (c : ℝ) (u : H10 n Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), ∀ j, pd (c • u) j x = c * pd u j x := by
  rw [ae_all_iff]
  intro j
  have h := Lp.coeFn_smul c (pdL n Ω j u)
  filter_upwards [pdL_ae j (c • u), pdL_ae j u, h] with x h0 h1 h3
  rw [← h0, ← h1, map_smul, h3, Pi.smul_apply, smul_eq_mul]

lemma norm_sq_H10 (u : H10 n Ω) :
    ‖u‖ ^ 2 = ∫ x in Ω, (val u x ^ 2 + ∑ i, pd u i x ^ 2) := by
  have h1 : ‖u‖ = ‖(u : JetL2 n Ω)‖ := rfl
  rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [real_inner_self_eq_norm_sq]
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [val, pd, grad]; rfl

lemma norm_toL2_sq (u : H10 n Ω) : ‖toL2 n Ω u‖ ^ 2 = ∫ x in Ω, val u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [val_ae u] with x hx
  rw [hx]; simp [sq]

lemma norm_pdL_sq (u : H10 n Ω) (j : Fin n) : ‖pdL n Ω j u‖ ^ 2 = ∫ x in Ω, pd u j x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [pdL_ae j u] with x hx
  rw [hx]; simp [sq]

lemma int_sq_le_norm (u : H10 n Ω) :
    (∫ x in Ω, val u x ^ 2) ≤ ‖u‖ ^ 2 ∧ ∀ j, (∫ x in Ω, pd u j x ^ 2) ≤ ‖u‖ ^ 2 := by
  have hv := (val_memLp u).integrable_sq
  have hp : ∀ j, Integrable (fun x => pd u j x ^ 2) (volume.restrict Ω) :=
    fun j => (pd_memLp u j).integrable_sq
  rw [norm_sq_H10, integral_add hv (integrable_finsetSum _ fun j _ => hp j),
    integral_finsetSum _ fun j _ => hp j]
  have h0 : ∀ j, 0 ≤ ∫ x in Ω, pd u j x ^ 2 := fun j => integral_nonneg fun _ => sq_nonneg _
  have hv0 : 0 ≤ ∫ x in Ω, val u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h0 j], fun j => ?_⟩
  have := Finset.single_le_sum (f := fun j => ∫ x in Ω, pd u j x ^ 2) (fun j _ => h0 j)
    (Finset.mem_univ j)
  linarith

lemma norm_toL2_le (u : H10 n Ω) : ‖toL2 n Ω u‖ ≤ ‖u‖ := by
  have := (int_sq_le_norm u).1
  rw [← norm_toL2_sq] at this
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 this

lemma norm_pdL_le (u : H10 n Ω) (j : Fin n) : ‖pdL n Ω j u‖ ≤ ‖u‖ := by
  have := (int_sq_le_norm u).2 j
  rw [← norm_pdL_sq] at this
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 this

/-- Cauchy–Schwarz for real `L²` functions. -/
lemma cs_meas {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => |f x|) (g := fun x => |g x|) (Eventually.of_forall fun x => abs_nonneg _)
    (Eventually.of_forall fun x => abs_nonneg _) (by simpa [Real.norm_eq_abs] using hf.norm) (by simpa [Real.norm_eq_abs] using hg.norm)
  have e : ∀ (k : X → ℝ), (∫ x, |k x| ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) = Real.sqrt (∫ x, k x ^ 2 ∂μ) := by
    intro k
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [Real.rpow_two, sq_abs]
  rw [e f, e g] at h
  exact h

/-! ## Time slices of the cylinder -/

lemma cyl_eq (T : ℝ) : (volume.restrict (Ω ×ˢ Ioo 0 T) : Measure (EuclideanSpace ℝ (Fin n) × ℝ)) =
    (volume.restrict Ω).prod (volume.restrict (Ioo 0 T)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

lemma ae_time_of_cyl {T : ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ → Prop}
    (h : ∀ᵐ q ∂(volume.restrict (Ω ×ˢ Ioo 0 T)), p q) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict Ω), p (x, t) := by
  rw [cyl_eq] at h
  have h2 : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)), p z.swap :=
    (Measure.measurePreserving_swap (μ := volume.restrict (Ioo 0 T))
      (ν := volume.restrict Ω)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

lemma aesm_time_of_cyl {T : ℝ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h : AEStronglyMeasurable f (volume.restrict (Ω ×ˢ Ioo 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), AEStronglyMeasurable (fun x => f (x, t)) (volume.restrict Ω) := by
  rw [cyl_eq] at h
  exact (h.comp_measurePreserving (Measure.measurePreserving_swap (μ := volume.restrict (Ioo 0 T))
      (ν := volume.restrict Ω))).prodMk_left

lemma ae_bound_of_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : MemLp f ⊤ μ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ q ∂μ, |f q| ≤ M := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with q hq
  have hlt := h.eLpNorm_lt_top
  rw [eLpNorm_exponent_top] at hlt ⊢
  have := ENNReal.toReal_mono hlt.ne hq
  rwa [toReal_enorm, Real.norm_eq_abs] at this

/-- A good time: measurable, bounded, symmetric and elliptic slices. -/
def GoodT (P : Coeffs n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ K t : ℝ) : Prop :=
  (∀ i j, AEStronglyMeasurable (fun x => P.a i j (x, t)) (volume.restrict Ω)) ∧
  AEStronglyMeasurable (fun x => P.c (x, t)) (volume.restrict Ω) ∧
  (∀ i j, AEStronglyMeasurable (fun x => P.a_t i j (x, t)) (volume.restrict Ω)) ∧
  AEStronglyMeasurable (fun x => P.c_t (x, t)) (volume.restrict Ω) ∧
  ∀ᵐ x ∂(volume.restrict Ω), (∀ i j, |P.a i j (x, t)| ≤ K) ∧ |P.c (x, t)| ≤ K ∧
    (∀ i j, |P.a_t i j (x, t)| ≤ K) ∧ |P.c_t (x, t)| ≤ K ∧
    (∀ i j, P.a i j (x, t) = P.a j i (x, t)) ∧
    ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, P.a i j (x, t) * ξ i * ξ j

lemma good_ae {T : ℝ} {P : Coeffs n} (hA : Assumption71 Ω T P) :
    ∃ θ K : ℝ, 0 < θ ∧ 0 ≤ K ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), GoodT P Ω θ K t := by
  obtain ⟨-, -, -, ha, hc, hat, hct, -, -, hsym, θ, hθ, hell⟩ := hA
  choose Ma hMa0 hMa using fun i j => ae_bound_of_top (ha i j)
  obtain ⟨Mc, hMc0, hMc⟩ := ae_bound_of_top hc
  choose Mat hMat0 hMat using fun i j => ae_bound_of_top (hat i j)
  obtain ⟨Mct, hMct0, hMct⟩ := ae_bound_of_top hct
  set K := (∑ i, ∑ j, Ma i j) + Mc + (∑ i, ∑ j, Mat i j) + Mct with hK
  have hS : ∀ (F : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ F i j) → ∀ i j, F i j ≤ ∑ i, ∑ j, F i j :=
    fun F hF i j => (Finset.single_le_sum (f := fun j => F i j) (fun j _ => hF i j)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, F i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hF i j) (Finset.mem_univ i))
  have s1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hMa0 i j
  have s2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hMat0 i j
  have hK0 : 0 ≤ K := by positivity
  refine ⟨θ, K, hθ, hK0, ?_⟩
  have h1 : ∀ᵐ q ∂(volume.restrict (Ω ×ˢ Ioo 0 T)), ∀ i j, |P.a i j q| ≤ Ma i j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hMa i
  have h2 : ∀ᵐ q ∂(volume.restrict (Ω ×ˢ Ioo 0 T)), ∀ i j, |P.a_t i j q| ≤ Mat i j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hMat i
  have h3 : ∀ᵐ q ∂(volume.restrict (Ω ×ˢ Ioo 0 T)), ∀ i j, P.a i j q = P.a j i q := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hsym i
  have hall : ∀ᵐ q ∂(volume.restrict (Ω ×ˢ Ioo 0 T)), (∀ i j, |P.a i j q| ≤ K) ∧ |P.c q| ≤ K ∧
      (∀ i j, |P.a_t i j q| ≤ K) ∧ |P.c_t q| ≤ K ∧ (∀ i j, P.a i j q = P.a j i q) ∧
      ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, P.a i j q * ξ i * ξ j := by
    filter_upwards [h1, hMc, h2, hMct, h3, hell] with q q1 q2 q3 q4 q5 q6
    refine ⟨fun i j => (q1 i j).trans ((hS Ma hMa0 i j).trans (by linarith)),
      q2.trans (by linarith), fun i j => (q3 i j).trans ((hS Mat hMat0 i j).trans (by linarith)),
      q4.trans (by linarith), q5, q6⟩
  have hA1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i j,
      AEStronglyMeasurable (fun x => P.a i j (x, t)) (volume.restrict Ω) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact aesm_time_of_cyl (ha i j).aestronglyMeasurable
  have hA2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i j,
      AEStronglyMeasurable (fun x => P.a_t i j (x, t)) (volume.restrict Ω) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact aesm_time_of_cyl (hat i j).aestronglyMeasurable
  filter_upwards [hA1, aesm_time_of_cyl hc.aestronglyMeasurable, hA2,
    aesm_time_of_cyl hct.aestronglyMeasurable, ae_time_of_cyl hall] with t t1 t2 t3 t4 t5
  exact ⟨t1, t2, t3, t4, t5⟩

/-! ## Generic forms with bounded coefficients -/

/-- Bounded measurable coefficients. -/
def GoodCoef (Ω : Set (EuclideanSpace ℝ (Fin n))) (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ) : Prop :=
  (∀ i j, AEStronglyMeasurable (a i j) (volume.restrict Ω)) ∧
  AEStronglyMeasurable c (volume.restrict Ω) ∧
  ∀ᵐ x ∂(volume.restrict Ω), (∀ i j, |a i j x| ≤ K) ∧ |c x| ≤ K

/-- The form `∑ᵢⱼ ∫ aᵢⱼ ∂ᵢu ∂ⱼv + ∫ c u v`. -/
noncomputable def gform (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u v : H10 n Ω) : ℝ :=
  (∑ i, ∑ j, ∫ x in Ω, a i j x * pd u i x * pd v j x) + ∫ x in Ω, c x * val u x * val v x

lemma form_eq_gform (P : Coeffs n) (u v : H10 n Ω) (t : ℝ) :
    form P u v t = gform (fun i j x => P.a i j (x, t)) (fun x => P.c (x, t)) u v := rfl

lemma form_t_eq_gform (P : Coeffs n) (u v : H10 n Ω) (t : ℝ) :
    form_t P u v t = gform (fun i j x => P.a_t i j (x, t)) (fun x => P.c_t (x, t)) u v := rfl

section term
variable {g φ ψ φ' : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}

lemma term_int (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hgb : ∀ᵐ x ∂(volume.restrict Ω), |g x| ≤ K) (hφ : MemLp φ 2 (volume.restrict Ω))
    (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    Integrable (fun x => g x * φ x * ψ x) (volume.restrict Ω) := by
  have hgp : MemLp (fun x => g x * φ x) 2 (volume.restrict Ω) := by
    refine hφ.of_le_mul (c := K) (hg.mul hφ.1) ?_
    filter_upwards [hgb] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  exact hgp.integrable_mul hψ

lemma term_bound (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hgb : ∀ᵐ x ∂(volume.restrict Ω), |g x| ≤ K) (hφ : MemLp φ 2 (volume.restrict Ω))
    (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    |∫ x in Ω, g x * φ x * ψ x| ≤
      K * (Real.sqrt (∫ x in Ω, φ x ^ 2) * Real.sqrt (∫ x in Ω, ψ x ^ 2)) := by
  have hK : 0 ≤ K ∨ ∀ᵐ x ∂(volume.restrict Ω), False := by
    by_cases h : 0 ≤ K
    · exact Or.inl h
    · right; filter_upwards [hgb] with x hx; exact h ((abs_nonneg _).trans hx)
  have hint := term_int hg hgb hφ hψ
  have hab : Integrable (fun x => |φ x| * |ψ x|) (volume.restrict Ω) := by
    have := hφ.norm.integrable_mul hψ.norm (p := 2) (q := 2)
    exact this.congr (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])
  rcases hK with hK | hF
  · calc |∫ x in Ω, g x * φ x * ψ x| ≤ ∫ x in Ω, |g x * φ x * ψ x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Ω, K * (|φ x| * |ψ x|) := by
          refine integral_mono_ae hint.abs (hab.const_mul K) ?_
          filter_upwards [hgb] with x hx
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right hx (by positivity)
      _ = K * ∫ x in Ω, |φ x| * |ψ x| := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (cs_meas hφ hψ) hK
  · have h0 : (volume.restrict Ω) = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      simpa using (ae_iff.1 hF)
    simp [h0]

lemma term_congr_left {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω), φ x = φ₁ x + φ₂ x)
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hgb : ∀ᵐ x ∂(volume.restrict Ω), |g x| ≤ K) (h1 : MemLp φ₁ 2 (volume.restrict Ω))
    (h2 : MemLp φ₂ 2 (volume.restrict Ω)) (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    ∫ x in Ω, g x * φ x * ψ x = (∫ x in Ω, g x * φ₁ x * ψ x) + ∫ x in Ω, g x * φ₂ x * ψ x := by
  rw [← integral_add (term_int hg hgb h1 hψ) (term_int hg hgb h2 hψ)]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]; ring

lemma term_congr_right {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω), ψ x = ψ₁ x + ψ₂ x)
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hgb : ∀ᵐ x ∂(volume.restrict Ω), |g x| ≤ K) (hφ : MemLp φ 2 (volume.restrict Ω))
    (h1 : MemLp ψ₁ 2 (volume.restrict Ω)) (h2 : MemLp ψ₂ 2 (volume.restrict Ω)) :
    ∫ x in Ω, g x * φ x * ψ x = (∫ x in Ω, g x * φ x * ψ₁ x) + ∫ x in Ω, g x * φ x * ψ₂ x := by
  rw [← integral_add (term_int hg hgb hφ h1) (term_int hg hgb hφ h2)]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]; ring

lemma term_smul_left {c : ℝ} (h : ∀ᵐ x ∂(volume.restrict Ω), φ' x = c * φ x) :
    ∫ x in Ω, g x * φ' x * ψ x = c * ∫ x in Ω, g x * φ x * ψ x := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]; ring

lemma term_smul_right {c : ℝ} {ψ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω), ψ' x = c * ψ x) :
    ∫ x in Ω, g x * φ x * ψ' x = c * ∫ x in Ω, g x * φ x * ψ x := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]; ring

end term

section gform
variable {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ}
  {K : ℝ}

lemma GoodCoef.ga (h : GoodCoef Ω a c K) (i j : Fin n) :
    ∀ᵐ x ∂(volume.restrict Ω), |a i j x| ≤ K := h.2.2.mono fun x hx => hx.1 i j

lemma GoodCoef.gc (h : GoodCoef Ω a c K) : ∀ᵐ x ∂(volume.restrict Ω), |c x| ≤ K :=
  h.2.2.mono fun x hx => hx.2

lemma gform_add_left (h : GoodCoef Ω a c K) (u₁ u₂ v : H10 n Ω) :
    gform a c (u₁ + u₂) v = gform a c u₁ v + gform a c u₂ v := by
  simp only [gform]
  have e1 : ∀ i j, ∫ x in Ω, a i j x * pd (u₁ + u₂) i x * pd v j x =
      (∫ x in Ω, a i j x * pd u₁ i x * pd v j x) + ∫ x in Ω, a i j x * pd u₂ i x * pd v j x :=
    fun i j => term_congr_left ((pd_add u₁ u₂).mono fun x hx => hx i) (h.1 i j) (h.ga i j)
      (pd_memLp u₁ i) (pd_memLp u₂ i) (pd_memLp v j)
  have e2 := term_congr_left (val_add u₁ u₂) h.2.1 h.gc (val_memLp u₁) (val_memLp u₂) (val_memLp v)
  simp only [e1, e2, Finset.sum_add_distrib]
  ring

lemma gform_add_right (h : GoodCoef Ω a c K) (u v₁ v₂ : H10 n Ω) :
    gform a c u (v₁ + v₂) = gform a c u v₁ + gform a c u v₂ := by
  simp only [gform]
  have e1 : ∀ i j, ∫ x in Ω, a i j x * pd u i x * pd (v₁ + v₂) j x =
      (∫ x in Ω, a i j x * pd u i x * pd v₁ j x) + ∫ x in Ω, a i j x * pd u i x * pd v₂ j x :=
    fun i j => term_congr_right ((pd_add v₁ v₂).mono fun x hx => hx j) (h.1 i j) (h.ga i j)
      (pd_memLp u i) (pd_memLp v₁ j) (pd_memLp v₂ j)
  have e2 := term_congr_right (val_add v₁ v₂) h.2.1 h.gc (val_memLp u) (val_memLp v₁) (val_memLp v₂)
  simp only [e1, e2, Finset.sum_add_distrib]
  ring

lemma gform_smul_left (r : ℝ) (u v : H10 n Ω) : gform a c (r • u) v = r * gform a c u v := by
  simp only [gform]
  have e1 : ∀ i j, ∫ x in Ω, a i j x * pd (r • u) i x * pd v j x =
      r * ∫ x in Ω, a i j x * pd u i x * pd v j x :=
    fun i j => term_smul_left ((pd_smul r u).mono fun x hx => hx i)
  have e2 := term_smul_left (g := c) (ψ := val v) (val_smul r u)
  simp only [e1, e2, ← Finset.mul_sum]
  ring

lemma gform_smul_right (r : ℝ) (u v : H10 n Ω) : gform a c u (r • v) = r * gform a c u v := by
  simp only [gform]
  have e1 : ∀ i j, ∫ x in Ω, a i j x * pd u i x * pd (r • v) j x =
      r * ∫ x in Ω, a i j x * pd u i x * pd v j x :=
    fun i j => term_smul_right ((pd_smul r v).mono fun x hx => hx j)
  have e2 := term_smul_right (g := c) (φ := val u) (val_smul r v)
  simp only [e1, e2, ← Finset.mul_sum]
  ring

lemma gform_bound (h : GoodCoef Ω a c K) (u v : H10 n Ω) :
    |gform a c u v| ≤ (K * ((n:ℝ) ^ 2 + 1)) * ‖u‖ * ‖v‖ := by
  have hK : 0 ≤ K ∨ (volume.restrict Ω) = 0 := by
    by_cases hk : 0 ≤ K
    · exact Or.inl hk
    · right
      have hF : ∀ᵐ x ∂(volume.restrict Ω), False := by
        filter_upwards [h.gc] with x hx using hk ((abs_nonneg _).trans hx)
      rw [← Measure.measure_univ_eq_zero]
      simpa using (ae_iff.1 hF)
  rcases hK with hK | h0
  swap
  · have hz : ∀ w : H10 n Ω, ‖w‖ = 0 := fun w => by
      have h1 := norm_sq_H10 w
      have h2 : ∫ x in Ω, (val w x ^ 2 + ∑ i, pd w i x ^ 2) = 0 := by
        simp only [h0, integral_zero_measure]
      rw [h2] at h1
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    simp [gform, h0, hz]
  have sq : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (w : H10 n Ω), (∫ x in Ω, φ x ^ 2) ≤ ‖w‖ ^ 2 →
      Real.sqrt (∫ x in Ω, φ x ^ 2) ≤ ‖w‖ := fun φ w hw => by
    rw [← Real.sqrt_sq (norm_nonneg w)]; exact Real.sqrt_le_sqrt hw
  have b1 : ∀ i j, |∫ x in Ω, a i j x * pd u i x * pd v j x| ≤ K * (‖u‖ * ‖v‖) := fun i j =>
    (term_bound (h.1 i j) (h.ga i j) (pd_memLp u i) (pd_memLp v j)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (sq _ u ((int_sq_le_norm u).2 i))
        (sq _ v ((int_sq_le_norm v).2 j)) (Real.sqrt_nonneg _) (norm_nonneg _)) hK)
  have b2 : |∫ x in Ω, c x * val u x * val v x| ≤ K * (‖u‖ * ‖v‖) :=
    (term_bound h.2.1 h.gc (val_memLp u) (val_memLp v)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (sq _ u (int_sq_le_norm u).1)
        (sq _ v (int_sq_le_norm v).1) (Real.sqrt_nonneg _) (norm_nonneg _)) hK)
  have bs : |∑ i, ∑ j, ∫ x in Ω, a i j x * pd u i x * pd v j x| ≤
      (n:ℝ) ^ 2 * (K * (‖u‖ * ‖v‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => b1 i j)).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [gform]
  calc _ ≤ |∑ i, ∑ j, ∫ x in Ω, a i j x * pd u i x * pd v j x| +
        |∫ x in Ω, c x * val u x * val v x| := abs_add_le _ _
    _ ≤ (n:ℝ) ^ 2 * (K * (‖u‖ * ‖v‖)) + K * (‖u‖ * ‖v‖) := add_le_add bs b2
    _ = (K * ((n:ℝ) ^ 2 + 1)) * ‖u‖ * ‖v‖ := by ring

/-- The form as a continuous bilinear map. -/
noncomputable def gCLM (h : GoodCoef Ω a c K) : H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (gform a c) (gform_add_left h)
    (fun r u v => gform_smul_left r u v) (gform_add_right h) (fun r u v => gform_smul_right r u v))
    (K * ((n:ℝ) ^ 2 + 1)) fun u v => by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]; exact gform_bound h u v

lemma gCLM_apply (h : GoodCoef Ω a c K) (u v : H10 n Ω) : gCLM h u v = gform a c u v := rfl

lemma gform_symm (h : GoodCoef Ω a c K) (hs : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, a i j x = a j i x)
    (u v : H10 n Ω) : gform a c u v = gform a c v u := by
  simp only [gform]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    rw [hx i j]; ring
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring

lemma gform_coer (h : GoodCoef Ω a c K) {θ : ℝ} (hθ : 0 < θ)
    (hell : ∀ᵐ x ∂(volume.restrict Ω), ∀ ξ : Fin n → ℝ,
      θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j) (u : H10 n Ω) :
    θ * ‖u‖ ^ 2 ≤ gform a c u u + (θ + K) * ‖toL2 n Ω u‖ ^ 2 := by
  have hA : ∀ i j, Integrable (fun x => a i j x * pd u i x * pd u j x) (volume.restrict Ω) :=
    fun i j => term_int (h.1 i j) (h.ga i j) (pd_memLp u i) (pd_memLp u j)
  have hC : Integrable (fun x => c x * val u x * val u x) (volume.restrict Ω) :=
    term_int h.2.1 h.gc (val_memLp u) (val_memLp u)
  have hv := (val_memLp u).integrable_sq
  have hp : ∀ j, Integrable (fun x => pd u j x ^ 2) (volume.restrict Ω) :=
    fun j => (pd_memLp u j).integrable_sq
  have hps : Integrable (fun x => ∑ i, pd u i x ^ 2) (volume.restrict Ω) :=
    integrable_finsetSum _ fun j _ => hp j
  have hAs : Integrable (fun x => ∑ i, ∑ j, a i j x * pd u i x * pd u j x) (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hA i j
  have e1 : (∑ i, ∑ j, ∫ x in Ω, a i j x * pd u i x * pd u j x) =
      ∫ x in Ω, ∑ i, ∑ j, a i j x * pd u i x * pd u j x := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hA i j]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hA i j).symm
  have i1 : θ * ∫ x in Ω, ∑ i, pd u i x ^ 2 ≤ ∫ x in Ω, ∑ i, ∑ j, a i j x * pd u i x * pd u j x := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hps.const_mul θ) hAs ?_
    filter_upwards [hell] with x hx using hx (fun i => pd u i x)
  have i2 : -K * ∫ x in Ω, val u x ^ 2 ≤ ∫ x in Ω, c x * val u x * val u x := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hv.const_mul (-K)) hC ?_
    filter_upwards [h.gc] with x hx
    have := (abs_le.1 hx).1
    nlinarith [sq_nonneg (val u x)]
  have hn : ‖u‖ ^ 2 = (∫ x in Ω, val u x ^ 2) + ∫ x in Ω, ∑ i, pd u i x ^ 2 := by
    rw [norm_sq_H10, integral_add hv hps]
  rw [norm_toL2_sq, hn]
  simp only [gform]
  rw [e1]
  nlinarith

end gform

/-! ## Slices of cylinder functions -/

lemma slice_aesm {T : ℝ} {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ω ×ˢ Ioo 0 T))) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : AEStronglyMeasurable p (volume.restrict Ω)) :
    AEStronglyMeasurable (fun t => ∫ x in Ω, g (x, t) * p x) (volume.restrict (Ioo 0 T)) := by
  rw [cyl_eq] at hg
  have hF : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ => g z * p z.1)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := hg.mul hp.comp_fst
  have hF' := hF.comp_measurePreserving (Measure.measurePreserving_swap
    (μ := volume.restrict (Ioo 0 T)) (ν := volume.restrict Ω))
  exact hF'.integral_prod_right'

lemma slice_sm {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg : StronglyMeasurable g)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : StronglyMeasurable p) :
    StronglyMeasurable (fun t => ∫ x in Ω, g (x, t) * p x) :=
  StronglyMeasurable.integral_prod_left' (μ := volume.restrict Ω) (hg.mul (hp.comp_measurable measurable_fst))

lemma val_sm (u : H10 n Ω) : StronglyMeasurable (val u) :=
  ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_stronglyMeasurable
    (Lp.stronglyMeasurable (u : JetL2 n Ω)))

lemma pd_sm (u : H10 n Ω) (j : Fin n) : StronglyMeasurable (pd u j) :=
  ((pdCLM n j).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable (u : JetL2 n Ω)))

lemma prodTest_fderiv {χ : EuclideanSpace ℝ (Fin n) → ℝ} {φ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ => χ q.1 * φ q.2) p (0, 1) =
      χ p.1 * deriv φ p.2 := by
  have hd : Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ => χ q.1 * φ q.2) :=
    ((hχ.comp contDiff_fst).mul (hφ.comp contDiff_snd)).differentiable (by simp)
  have hl : HasDerivAt (fun s : ℝ => p + ((0 : EuclideanSpace ℝ (Fin n)), s))
      ((0 : EuclideanSpace ℝ (Fin n)), (1:ℝ)) 0 :=
    ((hasDerivAt_const (0:ℝ) (0 : EuclideanSpace ℝ (Fin n))).prodMk (hasDerivAt_id (0:ℝ))).const_add p
  have h1 := (hd p).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  have hφd : HasDerivAt (fun s => φ (p.2 + s)) (deriv φ p.2) 0 := by
    have h := ((hφ.differentiable (by simp)) (p.2 + 0)).hasDerivAt
    simpa using h.comp_const_add p.2 0
  have h2 : HasDerivAt ((fun q : EuclideanSpace ℝ (Fin n) × ℝ => χ q.1 * φ q.2) ∘
      fun s : ℝ => p + ((0 : EuclideanSpace ℝ (Fin n)), s)) (χ p.1 * deriv φ p.2) 0 := by
    refine (hφd.const_mul (χ p.1)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp
  exact h1.unique h2

lemma slice_wd {T : ℝ} (hT : 0 < T) (hΩb : Bornology.IsBounded Ω)
    {g g' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hwd : HasWeakTimeDerivOnCylinder Ω T g g')
    (hg : MemLp g ⊤ (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hg' : MemLp g' ⊤ (volume.restrict (Ω ×ˢ Ioo 0 T)))
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (hχt : tsupport χ ⊆ Ω) {φ : ℝ → ℝ} (hφ : IsTestFn T φ) :
    ∫ t in Ioo 0 T, deriv φ t * ∫ x in Ω, g (x, t) * χ x =
      -∫ t in Ioo 0 T, φ t * ∫ x in Ω, g' (x, t) * χ x := by
  set Φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q => χ q.1 * φ q.2 with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := (hχ.comp contDiff_fst).mul (hφ.1.comp contDiff_snd)
  have hsupp : ∀ q, q ∉ tsupport χ ×ˢ tsupport φ → Φ q = 0 := by
    intro q hq
    simp only [mem_prod, not_and_or] at hq
    rcases hq with h | h
    · simp [hΦ, image_eq_zero_of_notMem_tsupport h]
    · simp [hΦ, image_eq_zero_of_notMem_tsupport h]
  have hΦs : HasCompactSupport Φ :=
    HasCompactSupport.intro (hχs.isCompact.prod hφ.2.1.isCompact) hsupp
  have hΦt : tsupport Φ ⊆ Ω ×ˢ Ioo 0 T := by
    refine (closure_minimal (fun q hq => by_contra fun h => (Function.mem_support.1 hq) (hsupp q h))
      ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans ?_
    exact prod_mono hχt hφ.2.2
  have key := hwd.2.2 Φ hΦc hΦs hΦt
  simp only [hΦ, prodTest_fderiv hχ hφ.1] at key
  -- Fubini on both sides
  have hfin : IsFiniteMeasure ((volume.restrict Ω).prod (volume.restrict (Ioo (0:ℝ) T))) := by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
    infer_instance
  obtain ⟨Kg, hKg0, hKg⟩ := ae_bound_of_top hg
  obtain ⟨Kg', hKg'0, hKg'⟩ := ae_bound_of_top hg'
  obtain ⟨Cχ, hCχ⟩ := hχ.continuous.bounded_above_of_compact_support hχs
  obtain ⟨Cφ, hCφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  obtain ⟨Cd, hCd⟩ := (hφ.1.continuous_deriv (by simp)).bounded_above_of_compact_support hφ.2.1.deriv
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  rw [cyl_eq] at hg hg' hKg hKg' key
  have i1 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × ℝ => g q * (χ q.1 * deriv φ q.2))
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
    refine (integrable_const (Kg * (Cχ * Cd))).mono'
      (hg.1.mul ((hχ.continuous.comp continuous_fst).mul
        ((hφ.1.continuous_deriv (by simp)).comp continuous_snd)).aestronglyMeasurable) ?_
    filter_upwards [hKg] with q hq
    rw [norm_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hq (mul_le_mul (hCχ _) (hCd _) (norm_nonneg _) hCχ0) (by positivity) hKg0
  have i2 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × ℝ => g' q * (χ q.1 * φ q.2))
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
    refine (integrable_const (Kg' * (Cχ * Cφ))).mono'
      (hg'.1.mul ((hχ.continuous.comp continuous_fst).mul
        (hφ.1.continuous.comp continuous_snd)).aestronglyMeasurable) ?_
    filter_upwards [hKg'] with q hq
    rw [norm_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hq (mul_le_mul (hCχ _) (hCφ _) (norm_nonneg _) hCχ0) (by positivity) hKg'0
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2] at key
  have e1 : ∀ t, ∫ x, g (x, t) * (χ x * deriv φ t) ∂(volume.restrict Ω) =
      deriv φ t * ∫ x in Ω, g (x, t) * χ x := by
    intro t; rw [← integral_const_mul]; congr 1; ext x; ring
  have e2 : ∀ t, ∫ x, g' (x, t) * (χ x * φ t) ∂(volume.restrict Ω) =
      φ t * ∫ x in Ω, g' (x, t) * χ x := by
    intro t; rw [← integral_const_mul]; congr 1; ext x; ring
  simp only [e1, e2] at key
  exact key

end HypA

-- ===== FormA2 =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace HypA
open HunterPDE.Hyperbolic HypW HypMain

/-! ## Bilinear maps from integrals of bounded families -/

section abstract
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma intg_of_bdd (G : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {C : ℝ}
    (hC : ∀ x y, ∀ᵐ s ∂μ, |G s x y| ≤ C * ‖x‖ * ‖y‖)
    (hm : ∀ x y, AEStronglyMeasurable (fun s => G s x y) μ) (x y : V) :
    Integrable (fun s => G s x y) μ :=
  (integrable_const (C * ‖x‖ * ‖y‖)).mono' (hm x y)
    ((hC x y).mono fun s hs => by rwa [Real.norm_eq_abs])

lemma intCLM_bound (G : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {C : ℝ}
    (hC : ∀ x y, ∀ᵐ s ∂μ, |G s x y| ≤ C * ‖x‖ * ‖y‖) (x y : V) :
    |∫ s, G s x y ∂μ| ≤ (|C| * μ.real univ) * ‖x‖ * ‖y‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun s => G s x y)
    ((hC x y).mono fun s hs => by rw [Real.norm_eq_abs]; exact hs)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have h1 : C * ‖x‖ * ‖y‖ ≤ |C| * ‖x‖ * ‖y‖ := by
    have := le_abs_self C
    have := mul_nonneg (norm_nonneg x) (norm_nonneg y)
    nlinarith
  have h2 : 0 ≤ μ.real univ := measureReal_nonneg
  calc C * ‖x‖ * ‖y‖ * μ.real univ ≤ |C| * ‖x‖ * ‖y‖ * μ.real univ :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = (|C| * μ.real univ) * ‖x‖ * ‖y‖ := by ring

/-- `(x, y) ↦ ∫ G(s)(x, y) dμ(s)` as a continuous bilinear map. -/
noncomputable def intCLM (G : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (C : ℝ)
    (hC : ∀ x y, ∀ᵐ s ∂μ, |G s x y| ≤ C * ‖x‖ * ‖y‖)
    (hm : ∀ x y, AEStronglyMeasurable (fun s => G s x y) μ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun x y => ∫ s, G s x y ∂μ)
    (fun x₁ x₂ y => by
      simp only [map_add, ContinuousLinearMap.add_apply]
      exact integral_add (intg_of_bdd G hC hm _ _) (intg_of_bdd G hC hm _ _))
    (fun r x y => by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun x y₁ y₂ => by
      simp only [map_add]
      exact integral_add (intg_of_bdd G hC hm _ _) (intg_of_bdd G hC hm _ _))
    (fun r x y => by
      simp only [map_smul, smul_eq_mul]
      exact integral_const_mul _ _))
    (|C| * μ.real univ) fun x y => by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
      exact intCLM_bound G hC x y

lemma intCLM_apply (G : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (C : ℝ)
    (hC : ∀ x y, ∀ᵐ s ∂μ, |G s x y| ≤ C * ‖x‖ * ‖y‖)
    (hm : ∀ x y, AEStronglyMeasurable (fun s => G s x y) μ) (x y : V) :
    intCLM (μ := μ) G C hC hm x y = ∫ s, G s x y ∂μ := rfl

lemma clm2_zero_of_span {S : Set V} (hS : Dense (Submodule.span ℝ S : Set V))
    (B : V →L[ℝ] V →L[ℝ] ℝ) (h : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) : ∀ x y, B x y = 0 := by
  have h1 : ∀ x ∈ S, B x = 0 := fun x hx =>
    ContinuousLinearMap.ext_on hS (fun y hy => by simp [h x hx y hy])
  have h2 : B = 0 := ContinuousLinearMap.ext_on hS (fun x hx => by simp [h1 x hx])
  intro x y
  simp [h2]

lemma clm2_eq_of_dense {D : Set V} (hD : Dense D) (B₁ B₂ : V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ x ∈ D, ∀ y ∈ D, B₁ x y = B₂ x y) : B₁ = B₂ := by
  have h1 : ∀ x ∈ D, B₁ x = B₂ x := fun x hx =>
    DFunLike.coe_injective (Continuous.ext_on hD (B₁ x).continuous (B₂ x).continuous
      (fun y hy => h x hx y hy))
  exact DFunLike.coe_injective (Continuous.ext_on hD B₁.continuous B₂.continuous h1)

end abstract

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-! ## Test jets -/

lemma span_testJets_dense :
    Dense (Submodule.span ℝ {x : H10 n Ω | (x : JetL2 n Ω) ∈ testJets n Ω} : Set (H10 n Ω)) := by
  set S : Set (H10 n Ω) := {x | (x : JetL2 n Ω) ∈ testJets n Ω}
  have hmap : (Submodule.span ℝ S).map (H10 n Ω).subtype = Submodule.span ℝ (testJets n Ω) := by
    rw [Submodule.map_span]
    congr 1
    ext F
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hF
      exact ⟨⟨F, (Submodule.le_topologicalClosure _) (Submodule.subset_span hF)⟩, hF, rfl⟩
  rw [Topology.IsInducing.subtypeVal.dense_iff]
  intro x
  have e : ((Submodule.span ℝ S).map (H10 n Ω).subtype : Set (JetL2 n Ω)) =
      Subtype.val '' (Submodule.span ℝ S : Set (H10 n Ω)) := by
    simp [Submodule.map_coe]
  have e2 : Subtype.val '' (Submodule.span ℝ S : Set (H10 n Ω)) =
      (Submodule.span ℝ (testJets n Ω) : Set (JetL2 n Ω)) := by rw [← e, hmap]
  erw [e2]
  have key : ∀ F : JetL2 n Ω, F ∈ H10 n Ω →
      F ∈ closure (Submodule.span ℝ (testJets n Ω) : Set (JetL2 n Ω)) := by
    intro F hF
    unfold H10 at hF
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hF
  exact key x.1 x.2

lemma gradient_apply_single (φ : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : gradient φ z i = fderiv ℝ φ z (EuclideanSpace.single i 1) := by
  have h1 : inner ℝ (gradient φ z) (EuclideanSpace.single i (1:ℝ)) = gradient φ z i := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [← h1]
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

lemma testJet_comp (x : H10 n Ω) (hx : (x : JetL2 n Ω) ∈ testJets n Ω) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      val x =ᵐ[volume.restrict Ω] φ ∧
      ∀ i, pd x i =ᵐ[volume.restrict Ω] fun z => fderiv ℝ φ z (EuclideanSpace.single i 1) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := hx
  refine ⟨φ, h1, h2, h3, ?_, fun i => ?_⟩
  · filter_upwards [h4] with z hz
    simp only [val, hz, WithLp.ofLp_toLp]
  · filter_upwards [h4] with z hz
    simp only [pd, grad, hz, WithLp.ofLp_toLp]
    exact gradient_apply_single φ z i

lemma pdφ_props {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ φ z v) ∧ HasCompactSupport (fun z => fderiv ℝ φ z v) ∧
      tsupport (fun z => fderiv ℝ φ z v) ⊆ Ω := by
  refine ⟨?_, hs.fderiv_apply (𝕜 := ℝ) v, (tsupport_fderiv_apply_subset ℝ v).trans ht⟩
  exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma slice_int {T : ℝ} (hΩb : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg : MemLp g ⊤ (volume.restrict (Ω ×ˢ Ioo 0 T))) {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχc : Continuous χ) (hχs : HasCompactSupport χ) :
    Integrable (fun t => ∫ x in Ω, g (x, t) * χ x) (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨Kg, hKg0, hKg⟩ := ae_bound_of_top hg
  obtain ⟨Cχ, hCχ⟩ := hχc.bounded_above_of_compact_support hχs
  rw [cyl_eq] at hg hKg
  have hi : Integrable (fun q : EuclideanSpace ℝ (Fin n) × ℝ => g q * χ q.1)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
    refine (integrable_const (Kg * Cχ)).mono' (hg.1.mul (hχc.comp continuous_fst).aestronglyMeasurable) ?_
    filter_upwards [hKg] with q hq
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hq (hCχ _) (norm_nonneg _) hKg0
  exact hi.integral_prod_right

lemma wd_sum {T : ℝ} {I J : Fin n → Fin n → ℝ → ℝ} {I0 J0 : ℝ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsTestFn T φ)
    (hI : ∀ i j, Integrable (I i j) (volume.restrict (Ioo 0 T)))
    (hI0 : Integrable I0 (volume.restrict (Ioo 0 T)))
    (hJ : ∀ i j, Integrable (J i j) (volume.restrict (Ioo 0 T)))
    (hJ0 : Integrable J0 (volume.restrict (Ioo 0 T)))
    (h : ∀ i j, ∫ t in Ioo 0 T, deriv φ t * I i j t = -∫ t in Ioo 0 T, φ t * J i j t)
    (h0 : ∫ t in Ioo 0 T, deriv φ t * I0 t = -∫ t in Ioo 0 T, φ t * J0 t) :
    ∫ t in Ioo 0 T, deriv φ t * ((∑ i, ∑ j, I i j t) + I0 t) =
      -∫ t in Ioo 0 T, φ t * ((∑ i, ∑ j, J i j t) + J0 t) := by
  have hdc : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have hds : HasCompactSupport (deriv φ) := hφ.2.1.deriv
  have m1 : ∀ f : ℝ → ℝ, Integrable f (volume.restrict (Ioo 0 T)) →
      Integrable (fun t => deriv φ t * f t) (volume.restrict (Ioo 0 T)) :=
    fun f hf => test_mul_int hdc hds hf
  have m2 : ∀ f : ℝ → ℝ, Integrable f (volume.restrict (Ioo 0 T)) →
      Integrable (fun t => φ t * f t) (volume.restrict (Ioo 0 T)) :=
    fun f hf => test_mul_int hφ.1.continuous hφ.2.1 hf
  have eL : ∫ t in Ioo 0 T, deriv φ t * ((∑ i, ∑ j, I i j t) + I0 t) =
      (∑ i, ∑ j, ∫ t in Ioo 0 T, deriv φ t * I i j t) + ∫ t in Ioo 0 T, deriv φ t * I0 t := by
    have : (fun t => deriv φ t * ((∑ i, ∑ j, I i j t) + I0 t)) =
        fun t => (∑ i, ∑ j, deriv φ t * I i j t) + deriv φ t * I0 t := by
      ext t; simp only [mul_add, Finset.mul_sum]
    rw [this, integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _
      fun j _ => m1 _ (hI i j)) (m1 _ hI0), integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => m1 _ (hI i j)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => m1 _ (hI i j)
  have eR : ∫ t in Ioo 0 T, φ t * ((∑ i, ∑ j, J i j t) + J0 t) =
      (∑ i, ∑ j, ∫ t in Ioo 0 T, φ t * J i j t) + ∫ t in Ioo 0 T, φ t * J0 t := by
    have : (fun t => φ t * ((∑ i, ∑ j, J i j t) + J0 t)) =
        fun t => (∑ i, ∑ j, φ t * J i j t) + φ t * J0 t := by
      ext t; simp only [mul_add, Finset.mul_sum]
    rw [this, integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _
      fun j _ => m2 _ (hJ i j)) (m2 _ hJ0), integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => m2 _ (hJ i j)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => m2 _ (hJ i j)
  rw [eL, eR, neg_add, h0]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => h i j

lemma wd_testJets {T : ℝ} {P : Coeffs n} (hA : Assumption71 Ω T P) {x y : H10 n Ω}
    (hx : (x : JetL2 n Ω) ∈ testJets n Ω) (hy : (y : JetL2 n Ω) ∈ testJets n Ω)
    (φ : ℝ → ℝ) (hφ : IsTestFn T φ) :
    ∫ t in Ioo 0 T, deriv φ t * form P x y t = -∫ t in Ioo 0 T, φ t * form_t P x y t := by
  obtain ⟨hΩo, hΩb, hT, ha, hc, hat, hct, hwa, hwc, -⟩ := hA
  obtain ⟨φ1, h1c, h1s, h1t, hv1, hp1⟩ := testJet_comp x hx
  obtain ⟨φ2, h2c, h2s, h2t, hv2, hp2⟩ := testJet_comp y hy
  set d1 : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z => fderiv ℝ φ1 z (EuclideanSpace.single i 1) with hd1
  set d2 : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z => fderiv ℝ φ2 z (EuclideanSpace.single i 1) with hd2
  have P1 := fun i => pdφ_props h1c h1s h1t (EuclideanSpace.single i (1:ℝ))
  have P2 := fun i => pdφ_props h2c h2s h2t (EuclideanSpace.single i (1:ℝ))
  set χ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j z => d1 i z * d2 j z with hχ
  set χ0 : EuclideanSpace ℝ (Fin n) → ℝ := fun z => φ1 z * φ2 z with hχ0
  have χs : ∀ i j, ContDiff ℝ ∞ (χ i j) ∧ HasCompactSupport (χ i j) ∧ tsupport (χ i j) ⊆ Ω :=
    fun i j => ⟨(P1 i).1.mul (P2 j).1, (P1 i).2.1.mul_right,
      (tsupport_mul_subset_left).trans (P1 i).2.2⟩
  have χ0s : ContDiff ℝ ∞ χ0 ∧ HasCompactSupport χ0 ∧ tsupport χ0 ⊆ Ω :=
    ⟨h1c.mul h2c, h1s.mul_right, (tsupport_mul_subset_left).trans h1t⟩
  have hF : ∀ (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (C : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (t : ℝ),
      ((∑ i, ∑ j, ∫ z in Ω, A i j (z, t) * pd x i z * pd y j z) +
        ∫ z in Ω, C (z, t) * val x z * val y z) =
      (∑ i, ∑ j, ∫ z in Ω, A i j (z, t) * χ i j z) + ∫ z in Ω, C (z, t) * χ0 z := by
    intro A C t
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine integral_congr_ae ?_
      filter_upwards [hp1 i, hp2 j] with z hz1 hz2
      rw [hz1, hz2, hχ]; ring
    · refine integral_congr_ae ?_
      filter_upwards [hv1, hv2] with z hz1 hz2
      rw [hz1, hz2, hχ0]; ring
  simp only [form, form_t, hF]
  refine wd_sum hφ (fun i j => slice_int hΩb (ha i j) (χs i j).1.continuous (χs i j).2.1)
    (slice_int hΩb hc χ0s.1.continuous χ0s.2.1)
    (fun i j => slice_int hΩb (hat i j) (χs i j).1.continuous (χs i j).2.1)
    (slice_int hΩb hct χ0s.1.continuous χ0s.2.1) (fun i j => ?_) ?_
  · exact slice_wd hT hΩb (hwa i j) (ha i j) (hat i j) (χs i j).1 (χs i j).2.1 (χs i j).2.2 hφ
  · exact slice_wd hT hΩb hwc hc hct χ0s.1 χ0s.2.1 χ0s.2.2 hφ

/-! ## Pieces of the construction -/

section construct
variable {P : Coeffs n}

lemma goodT_coef {θ K t : ℝ} (h : GoodT P Ω θ K t) :
    GoodCoef Ω (fun i j x => P.a i j (x, t)) (fun x => P.c (x, t)) K :=
  ⟨h.1, h.2.1, h.2.2.2.2.mono fun x hx => ⟨hx.1, hx.2.1⟩⟩

/-- The form at good times, `0` elsewhere. -/
noncomputable def Bf (P : Coeffs n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ K t : ℝ) :
    H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ := by
  classical
  exact if h : GoodT P Ω θ K t then gCLM (goodT_coef h) else 0

lemma Bf_good {θ K t : ℝ} (h : GoodT P Ω θ K t) (x y : H10 n Ω) :
    Bf P Ω θ K t x y = form P x y t := by
  classical
  simp only [Bf, dif_pos h, gCLM_apply]
  rfl

lemma Bf_bound {θ K : ℝ} (hK : 0 ≤ K) (t : ℝ) (x y : H10 n Ω) :
    |Bf P Ω θ K t x y| ≤ (K * ((n:ℝ) ^ 2 + 1)) * ‖x‖ * ‖y‖ := by
  classical
  by_cases h : GoodT P Ω θ K t
  · simp only [Bf, dif_pos h, gCLM_apply]
    exact gform_bound (goodT_coef h) x y
  · simp only [Bf, dif_neg h, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

/-- Time-derivative form built from measurable coefficient versions on a measurable good set. -/
noncomputable def Apr (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (at' : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (ct' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (K : ℝ) (G : Set ℝ) (t : ℝ) :
    H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ := by
  classical
  exact if h : t ∈ G ∧ GoodCoef Ω (fun i j x => at' i j (x, t)) (fun x => ct' (x, t)) K
    then gCLM h.2 else 0

lemma Apr_bound {at' : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {ct' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {G : Set ℝ} (t : ℝ)
    (x y : H10 n Ω) :
    |Apr Ω at' ct' K G t x y| ≤ (K * ((n:ℝ) ^ 2 + 1)) * ‖x‖ * ‖y‖ := by
  classical
  by_cases h : t ∈ G ∧ GoodCoef Ω (fun i j x => at' i j (x, t)) (fun x => ct' (x, t)) K
  · simp only [Apr, dif_pos h, gCLM_apply]
    exact gform_bound h.2 x y
  · simp only [Apr, dif_neg h, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

lemma gform_slice_sm {at' : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {ct' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (ha : ∀ i j, StronglyMeasurable (at' i j))
    (hc : StronglyMeasurable ct') (x y : H10 n Ω) :
    StronglyMeasurable (fun t => gform (Ω := Ω) (fun i j z => at' i j (z, t)) (fun z => ct' (z, t)) x y) := by
  have e : (fun t => gform (Ω := Ω) (fun i j z => at' i j (z, t)) (fun z => ct' (z, t)) x y) =
      fun t => (∑ i, ∑ j, ∫ z in Ω, at' i j (z, t) * (pd x i z * pd y j z)) +
        ∫ z in Ω, ct' (z, t) * (val x z * val y z) := by
    funext t; simp only [gform, mul_assoc]
  rw [e]
  exact (Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _
    fun j _ => slice_sm (ha i j) ((pd_sm x i).mul (pd_sm y j))).add
      (slice_sm hc ((val_sm x).mul (val_sm y)))

lemma Apr_meas {at' : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {ct' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {K : ℝ} {G : Set ℝ} (hG : MeasurableSet G)
    (hGc : ∀ t ∈ G, GoodCoef Ω (fun i j x => at' i j (x, t)) (fun x => ct' (x, t)) K)
    (ha : ∀ i j, StronglyMeasurable (at' i j)) (hc : StronglyMeasurable ct') (x y : H10 n Ω) :
    Measurable (fun t => Apr Ω at' ct' K G t x y) := by
  classical
  have e : (fun t => Apr Ω at' ct' K G t x y) = G.indicator
      (fun t => gform (Ω := Ω) (fun i j z => at' i j (z, t)) (fun z => ct' (z, t)) x y) := by
    funext t
    by_cases ht : t ∈ G
    · simp only [Apr, dif_pos (And.intro ht (hGc t ht)), gCLM_apply, indicator_of_mem ht]
    · have : ¬ (t ∈ G ∧ GoodCoef Ω (fun i j x => at' i j (x, t)) (fun x => ct' (x, t)) K) :=
        fun h => ht h.1
      simp only [Apr, dif_neg this, ContinuousLinearMap.zero_apply, indicator_of_notMem ht]
  rw [e]
  exact (gform_slice_sm ha hc x y).measurable.indicator hG

lemma form_aesm {T : ℝ} (hA : Assumption71 Ω T P) (x y : H10 n Ω) :
    AEStronglyMeasurable (fun t => form P x y t) (volume.restrict (Ioo 0 T)) := by
  obtain ⟨-, -, -, ha, hc, -⟩ := hA
  have e : (fun t => form P x y t) =
      fun t => (∑ i, ∑ j, ∫ z in Ω, P.a i j (z, t) * (pd x i z * pd y j z)) +
        ∫ z in Ω, P.c (z, t) * (val x z * val y z) := by
    funext t; simp only [form, mul_assoc]
  rw [e]
  exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
    fun j _ => slice_aesm (ha i j).1 ((pd_sm x i).mul (pd_sm y j)).aestronglyMeasurable).add
      (slice_aesm hc.1 ((val_sm x).mul (val_sm y)).aestronglyMeasurable)

lemma le_on_Icc_of_ae {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), f t ≤ g t) :
    ∀ t ∈ Icc 0 T, f t ≤ g t := by
  have h1 := eqOn_Icc_of_ae hT (f := fun t => max (f t - g t) 0) (g := fun _ => (0:ℝ))
    (Continuous.comp_continuousOn (g := fun u : ℝ => max u 0) (continuous_id.max continuous_const) (hf.sub hg)) continuousOn_const
    (h.mono fun t ht => by simp only [max_eq_right (sub_nonpos.2 ht)])
  intro t ht
  have := h1 ht
  simp only at this
  have := le_max_left (f t - g t) 0
  linarith

end construct

end HypA

-- ===== FormA3 =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace HypA
open HunterPDE.Hyperbolic HypW HypMain

set_option maxHeartbeats 4000000 in
theorem formA_main {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (P : Coeffs n) (hA : Assumption71 Ω T P) :
    ∃ (A A' : ℝ → H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ) (M θ lam : ℝ), 0 < θ ∧
      (∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖) ∧
      (∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖) ∧
      (∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x) ∧
      (∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖toL2 n Ω x‖ ^ 2) ∧
      (∀ x y, Measurable (fun t => A' t x y)) ∧
      (∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x y,
        form P x y t = A t x y ∧ form_t P x y t = A' t x y) := by
  have hA0 := hA
  obtain ⟨hΩo, hΩb, hT, ha, hc, hat, hct, hwa, hwc, -⟩ := hA0
  obtain ⟨θ, K, hθ, hK, hgood⟩ := good_ae hA
  set M : ℝ := K * ((n:ℝ) ^ 2 + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  -- measurable versions of the time-derivative coefficients
  obtain ⟨atm, hatm_sm, hatm_ae⟩ : ∃ atm : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      (∀ i j, StronglyMeasurable (atm i j)) ∧
      ∀ i j, P.a_t i j =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] atm i j :=
    ⟨fun i j => (hat i j).1.mk (P.a_t i j), fun i j => (hat i j).1.stronglyMeasurable_mk,
      fun i j => (hat i j).1.ae_eq_mk⟩
  obtain ⟨ctm, hctm_sm, hctm_ae⟩ : ∃ ctm : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      StronglyMeasurable ctm ∧ P.c_t =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] ctm :=
    ⟨hct.1.mk P.c_t, hct.1.stronglyMeasurable_mk, hct.1.ae_eq_mk⟩
  set Good' : ℝ → Prop := fun t => GoodT P Ω θ K t ∧
    (∀ i j, (fun x => P.a_t i j (x, t)) =ᵐ[volume.restrict Ω] fun x => atm i j (x, t)) ∧
    (fun x => P.c_t (x, t)) =ᵐ[volume.restrict Ω] fun x => ctm (x, t) with hGood'
  have hgood' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Good' t := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i j,
        ∀ᵐ x ∂(volume.restrict Ω), P.a_t i j (x, t) = atm i j (x, t) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      exact ae_time_of_cyl (p := fun q => P.a_t i j q = atm i j q) (hatm_ae i j)
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        ∀ᵐ x ∂(volume.restrict Ω), P.c_t (x, t) = ctm (x, t) :=
      ae_time_of_cyl (p := fun q => P.c_t q = ctm q) hctm_ae
    filter_upwards [hgood, h1, h2] with t t1 t2 t3
    exact ⟨t1, t2, t3⟩
  set N : Set ℝ := {t | ¬ (t ∈ Ioo 0 T → Good' t)} with hN
  have hN0 : volume N = 0 := ae_iff.1 ((ae_restrict_iff' measurableSet_Ioo).1 hgood')
  set G : Set ℝ := Ioo 0 T \ toMeasurable volume N with hG
  have hGm : MeasurableSet G := measurableSet_Ioo.diff (measurableSet_toMeasurable _ _)
  have hGgood : ∀ t ∈ G, Good' t := by
    intro t ht
    have h1 : t ∉ N := fun h => ht.2 (subset_toMeasurable _ _ h)
    simp only [hN, mem_setOf_eq, not_not] at h1
    exact h1 ht.1
  have hGae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ G := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have : volume (toMeasurable volume N) = 0 := by rw [measure_toMeasurable]; exact hN0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with t ht ht'
    exact ⟨ht', ht⟩
  have hGc : ∀ t ∈ G, GoodCoef Ω (fun i j x => atm i j (x, t)) (fun x => ctm (x, t)) K := by
    intro t ht
    obtain ⟨g1, g2, g3⟩ := hGgood t ht
    refine ⟨fun i j => ((hatm_sm i j).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      (hctm_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
    have g2' : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, P.a_t i j (x, t) = atm i j (x, t) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact g2 i
    filter_upwards [g1.2.2.2.2, g2', g3] with x hx hx2 hx3
    refine ⟨fun i j => ?_, ?_⟩
    · rw [← hx2 i j]; exact hx.2.2.1 i j
    · rw [← hx3]; exact hx.2.2.2.1
  -- the derivative form
  set A' : ℝ → H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ := Apr Ω atm ctm K G with hA'
  have hA'good : ∀ t ∈ G, ∀ x y, A' t x y = form_t P x y t := by
    intro t ht x y
    classical
    obtain ⟨g1, g2, g3⟩ := hGgood t ht
    simp only [hA', Apr, dif_pos (And.intro ht (hGc t ht)), gCLM_apply, form_t_eq_gform, gform]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
      filter_upwards [g2 i j] with z hz
      simp only [hz]
    · refine integral_congr_ae ?_
      filter_upwards [g3] with z hz
      simp only [hz]
  have hA'b : ∀ t x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖ := fun t x y => Apr_bound hK t x y
  have hA'm : ∀ x y, Measurable (fun t => A' t x y) :=
    fun x y => Apr_meas hGm hGc hatm_sm hctm_sm x y
  have hA'ii : ∀ x y a b, IntervalIntegrable (fun r => A' r x y) volume a b := by
    intro x y a b
    refine ⟨?_, ?_⟩ <;>
    refine Measure.integrableOn_of_bounded (M := M * ‖x‖ * ‖y‖) (by simp)
      (hA'm x y).aestronglyMeasurable (Eventually.of_forall fun r => ?_) <;>
    rw [Real.norm_eq_abs] <;> exact hA'b r x y
  -- the form at good times
  set B := Bf P Ω θ K with hB
  have hBb : ∀ t x y, |B t x y| ≤ M * ‖x‖ * ‖y‖ := fun t x y => Bf_bound hK t x y
  have hBae : ∀ x y, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), B t x y = form P x y t := by
    intro x y; filter_upwards [hgood] with t ht; exact Bf_good ht x y
  have hBm : ∀ x y, AEStronglyMeasurable (fun t => B t x y) (volume.restrict (Ioo 0 T)) :=
    fun x y => (form_aesm hA x y).congr ((hBae x y).mono fun t ht => ht.symm)
  have hA'ae : ∀ x y, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), A' t x y = form_t P x y t := by
    intro x y; filter_upwards [hGae] with t ht; exact hA'good t ht x y
  have hBi : ∀ x y, Integrable (fun t => B t x y) (volume.restrict (Ioo 0 T)) :=
    fun x y => intg_of_bdd B (fun x y => Eventually.of_forall fun s => hBb s x y) hBm x y
  have hA'i : ∀ x y, Integrable (fun t => A' t x y) (volume.restrict (Ioo 0 T)) :=
    fun x y => intg_of_bdd A' (fun x y => Eventually.of_forall fun s => hA'b s x y)
      (fun x y => (hA'm x y).aestronglyMeasurable) x y
  -- weak derivative identity for all `x, y`
  have hWD : ∀ φ, IsTestFn T φ → ∀ x y,
      ∫ t in Ioo 0 T, deriv φ t * B t x y = -∫ t in Ioo 0 T, φ t * A' t x y := by
    intro φ hφ
    obtain ⟨Cφ, hCφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
    obtain ⟨Cd, hCd⟩ :=
      (hφ.1.continuous_deriv (by simp)).bounded_above_of_compact_support hφ.2.1.deriv
    have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
    have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0)
    set Gφ : ℝ → H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ := fun s => deriv φ s • B s + φ s • A' s
      with hGφ
    have hGap : ∀ s x y, Gφ s x y = deriv φ s * B s x y + φ s * A' s x y := by
      intro s x y; simp [hGφ]
    have hGb : ∀ x y, ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
        |Gφ s x y| ≤ ((Cd + Cφ) * M) * ‖x‖ * ‖y‖ := by
      intro x y
      refine Eventually.of_forall fun s => ?_
      rw [hGap]
      have e1 := hBb s x y
      have e2 := hA'b s x y
      have d1 : |deriv φ s| ≤ Cd := by simpa [Real.norm_eq_abs] using hCd s
      have d2 : |φ s| ≤ Cφ := by simpa [Real.norm_eq_abs] using hCφ s
      calc |deriv φ s * B s x y + φ s * A' s x y|
          ≤ |deriv φ s| * |B s x y| + |φ s| * |A' s x y| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ Cd * (M * ‖x‖ * ‖y‖) + Cφ * (M * ‖x‖ * ‖y‖) :=
            add_le_add (mul_le_mul d1 e1 (abs_nonneg _) hCd0) (mul_le_mul d2 e2 (abs_nonneg _) hCφ0)
        _ = ((Cd + Cφ) * M) * ‖x‖ * ‖y‖ := by ring
    have hGm : ∀ x y, AEStronglyMeasurable (fun s => Gφ s x y) (volume.restrict (Ioo 0 T)) := by
      intro x y
      simp only [hGap]
      exact ((hφ.1.continuous_deriv (by simp)).aestronglyMeasurable.mul (hBm x y)).add
        (hφ.1.continuous.aestronglyMeasurable.mul (hA'm x y).aestronglyMeasurable)
    have hsplit : ∀ x y, ∫ s in Ioo 0 T, Gφ s x y =
        (∫ t in Ioo 0 T, deriv φ t * B t x y) + ∫ t in Ioo 0 T, φ t * A' t x y := by
      intro x y
      simp only [hGap]
      exact integral_add (test_mul_int (hφ.1.continuous_deriv (by simp)) hφ.2.1.deriv (hBi x y))
        (test_mul_int hφ.1.continuous hφ.2.1 (hA'i x y))
    have hz := clm2_zero_of_span span_testJets_dense
      (intCLM (μ := volume.restrict (Ioo 0 T)) Gφ _ hGb hGm) (by
        intro x hx y hy
        rw [intCLM_apply, hsplit]
        have e1 : ∫ t in Ioo 0 T, deriv φ t * B t x y =
            ∫ t in Ioo 0 T, deriv φ t * form P x y t :=
          integral_congr_ae ((hBae x y).mono fun t (ht : B t x y = form P x y t) => by simp only [ht])
        have e2 : ∫ t in Ioo 0 T, φ t * A' t x y = ∫ t in Ioo 0 T, φ t * form_t P x y t :=
          integral_congr_ae ((hA'ae x y).mono fun t (ht : A' t x y = form_t P x y t) => by simp only [ht])
        rw [e1, e2, wd_testJets hA hx hy φ hφ, neg_add_cancel])
    intro x y
    have := hz x y
    rw [intCLM_apply, hsplit] at this
    linarith
  have hdbr : ∀ x y, ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      B t x y = C + ∫ s in (0:ℝ)..t, A' s x y :=
    fun x y => dbr_scalar hT (hBi x y) (hA'i x y) (fun φ hφ => hWD φ hφ x y)
  -- primitives
  have hQb : ∀ t : ℝ, ∀ x y, ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), |A' s x y| ≤ M * ‖x‖ * ‖y‖ :=
    fun t x y => Eventually.of_forall fun s => hA'b s x y
  set Q : ℝ → H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ := fun t =>
    intCLM (μ := volume.restrict (Ioc 0 t)) A' M (hQb t)
      (fun x y => (hA'm x y).aestronglyMeasurable) with hQ
  have hQap : ∀ t, 0 ≤ t → ∀ x y, Q t x y = ∫ r in (0:ℝ)..t, A' r x y := by
    intro t ht x y
    simp only [hQ, intCLM_apply]
    rw [intervalIntegral.integral_of_le ht]
  have hPc : ∀ x y, Continuous (fun t => ∫ r in (0:ℝ)..t, A' r x y) :=
    fun x y => intervalIntegral.continuous_primitive (hA'ii x y) 0
  have hQb' : ∀ s ∈ Ioo 0 T, ∀ x y, |Q s x y| ≤ (M * T) * ‖x‖ * ‖y‖ := by
    intro s hs x y
    simp only [hQ]
    refine (intCLM_bound A' (hQb s) x y).trans ?_
    rw [abs_of_nonneg hM0, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hs.1.le]
    have hxy := mul_nonneg (norm_nonneg x) (norm_nonneg y)
    have : M * (s - 0) ≤ M * T := by nlinarith [hs.2]
    calc M * (s - 0) * ‖x‖ * ‖y‖ = (M * (s - 0)) * (‖x‖ * ‖y‖) := by ring
      _ ≤ (M * T) * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_right this hxy
      _ = (M * T) * ‖x‖ * ‖y‖ := by ring
  set GB : ℝ → H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ := fun s => B s - Q s with hGB
  have hGBb : ∀ x y, ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      |GB s x y| ≤ (M + M * T) * ‖x‖ * ‖y‖ := by
    intro x y
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [hGB, ContinuousLinearMap.sub_apply]
    have h1 := abs_sub (B s x y) (Q s x y)
    have h2 := hBb s x y
    have h3 := hQb' s hs x y
    have e : (M + M * T) * ‖x‖ * ‖y‖ = M * ‖x‖ * ‖y‖ + M * T * ‖x‖ * ‖y‖ := by ring
    linarith
  have hGBm : ∀ x y, AEStronglyMeasurable (fun s => GB s x y) (volume.restrict (Ioo 0 T)) := by
    intro x y
    have : (fun s => B s x y - ∫ r in (0:ℝ)..s, A' r x y) =ᵐ[volume.restrict (Ioo 0 T)]
        fun s => GB s x y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp only [hGB, ContinuousLinearMap.sub_apply, hQap s hs.1.le]
    exact ((hBm x y).sub (hPc x y).aestronglyMeasurable).congr this
  set c0 : H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ :=
    T⁻¹ • intCLM (μ := volume.restrict (Ioo 0 T)) GB _ hGBb hGBm with hc0
  set A : ℝ → H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ := fun t => c0 + Q t with hAdef
  have hAae : ∀ x y, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), A t x y = B t x y := by
    intro x y
    obtain ⟨C, hC⟩ := hdbr x y
    have hc0v : c0 x y = C := by
      simp only [hc0, ContinuousLinearMap.smul_apply, intCLM_apply, smul_eq_mul]
      have : ∫ s in Ioo 0 T, GB s x y = ∫ s in Ioo 0 T, C := by
        refine integral_congr_ae ?_
        filter_upwards [hC, ae_restrict_mem measurableSet_Ioo] with s hs hs'
        simp only [hGB, ContinuousLinearMap.sub_apply, hQap s hs'.1.le, hs]
        ring
      rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
      field_simp
    filter_upwards [hC, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    simp only [hAdef, ContinuousLinearMap.add_apply, hc0v, hQap t ht'.1.le, ht]
  have hAc : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T) := by
    intro x y
    have : EqOn (fun t => c0 x y + ∫ r in (0:ℝ)..t, A' r x y) (fun t => A t x y) (Icc 0 T) := by
      intro t ht
      simp only [hAdef, ContinuousLinearMap.add_apply, hQap t ht.1]
    exact (continuous_const.add (hPc x y)).continuousOn.congr this.symm
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (H10 n Ω)
  refine ⟨A, A', M, θ, θ + K, hθ, ?_, ?_, ?_, ?_, hA'm, ?_, ?_⟩
  · intro t ht x y
    refine le_on_Icc_of_ae hT (f := fun t => |A t x y|) (g := fun _ => M * ‖x‖ * ‖y‖)
      (hAc x y).abs continuousOn_const ?_ t ht
    filter_upwards [hAae x y] with s hs
    simp only [hs]
    exact hBb s x y
  · intro t ht x y; exact hA'b t x y
  · intro t ht x y
    refine eqOn_Icc_of_ae hT (hAc x y) (hAc y x) ?_ ht
    filter_upwards [hAae x y, hAae y x, hgood] with s h1 h2 h3
    rw [h1, h2, Bf_good h3, Bf_good h3, form_eq_gform, form_eq_gform,
      gform_symm (goodT_coef h3) (h3.2.2.2.2.mono fun z hz => hz.2.2.2.2.1)]
  · intro t ht x
    refine le_on_Icc_of_ae hT (f := fun _ => θ * ‖x‖ ^ 2)
      (g := fun t => A t x x + (θ + K) * ‖toL2 n Ω x‖ ^ 2) continuousOn_const
      ((hAc x x).add continuousOn_const) ?_ t ht
    filter_upwards [hAae x x, hgood] with s h1 h3
    rw [h1, Bf_good h3, form_eq_gform]
    exact gform_coer (goodT_coef h3) hθ (h3.2.2.2.2.mono fun z hz => hz.2.2.2.2.2) x
  · intro x y s hs t ht
    simp only [hAdef, ContinuousLinearMap.add_apply, hQap t ht.1, hQap s hs.1]
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hA'ii x y 0 t) (hA'ii x y 0 s)]
  · have hall : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ D, ∀ y ∈ D, A t x y = B t x y := by
      rw [ae_ball_iff hDc]; intro x hx
      rw [ae_ball_iff hDc]; intro y hy
      exact hAae x y
    filter_upwards [hall, hGae] with t ht hGt
    have hgt := (hGgood t hGt).1
    have hEq := clm2_eq_of_dense hDd (A t) (B t) ht
    intro x y
    refine ⟨?_, (hA'good t hGt x y).symm⟩
    rw [hEq, Bf_good hgt]

end HypA

open HunterPDE.Hyperbolic MeasureTheory Set in
theorem solution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (P : Coeffs n) (hA : Assumption71 Ω T P) :
    ∃ (A A' : ℝ → H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ) (M θ lam : ℝ), 0 < θ ∧
      (∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖) ∧
      (∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖) ∧
      (∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x) ∧
      (∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖toL2 n Ω x‖ ^ 2) ∧
      (∀ x y, Measurable (fun t => A' t x y)) ∧
      (∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x y,
        form P x y t = A t x y ∧ form_t P x y t = A' t x y) :=
  HypA.formA_main Ω T P hA
