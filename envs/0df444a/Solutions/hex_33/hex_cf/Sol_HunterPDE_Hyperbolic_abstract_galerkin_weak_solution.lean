-- Prove2me | solution 1 for HunterPDE.Hyperbolic.abstract_galerkin_weak_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:31:13.369507+00:00
-- url     : https://prove2.me/submissions/42e0617c-d17d-485e-bc16-2f2a4468489d

import Mathlib
import Definitions.hex_28.hex_ae.Def_HunterPDE_Hyperbolic_WeakTimeDeriv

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

-- ===== ACCalc =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

section prim
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- `f` is the primitive of the integrable `f'` on `[a, b]`. -/
def IsPrim (f f' : ℝ → X) (a b : ℝ) : Prop :=
  IntegrableOn f' (Icc a b) ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f t - f s = ∫ r in s..t, f' r

lemma IsPrim.intervalIntegrable {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f' volume s t := by
  refine (h.1.mono_set ?_).intervalIntegrable
  intro x hx
  rcases le_total s t with hst | hst
  · rw [uIcc_of_le hst] at hx; exact ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
  · rw [uIcc_of_ge hst] at hx; exact ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩

lemma IsPrim.eq_add {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) (hab : a ≤ b) :
    ∀ t ∈ Icc a b, f t = f a + ∫ r in a..t, f' r := by
  intro t ht
  rw [← h.2 a ⟨le_rfl, hab⟩ t ht]; abel

lemma IsPrim.continuousOn {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) :
    ContinuousOn f (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f') (a := a)
      (b := b) (by rw [uIcc_of_le hab]; exact h.1)
    rw [uIcc_of_le hab] at hc
    exact (continuousOn_const.add hc).congr fun t ht => h.eq_add hab t ht
  · rw [Icc_eq_empty (not_le.2 hab)]; exact continuousOn_empty _

lemma IsPrim.hasDerivAt_ae {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) :
    ∀ᵐ t, t ∈ Ioo a b → HasDerivAt f (f' t) t := by
  rcases le_or_gt a b with hab | hab
  · have hI : IntervalIntegrable f' volume a b := h.intervalIntegrable ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    filter_upwards [hI.ae_hasDerivAt_integral] with t ht htI
    have hu : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self htI
    have ha : a ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩
    have hd := (ht hu a ha).const_add (f a)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
    exact h.eq_add hab s (Ioo_subset_Icc_self hs)
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hab.le)

lemma IsPrim.norm_sub_le {f f' : ℝ → X} {a b : ℝ} (h : IsPrim f f' a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖f t - f s‖ ≤ ∫ r in s..t, ‖f' r‖ := by
  rw [h.2 s hs t ht]; exact intervalIntegral.norm_integral_le_integral_norm hst

end prim

/-- Domination criterion for absolute continuity. -/
lemma ac_of_dominated {Y : Type*} [PseudoMetricSpace Y] {φ : ℝ → Y} {ψ : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C) (hψ : AbsolutelyContinuousOnInterval ψ a b)
    (hd : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, dist (φ s) (φ t) ≤ C * dist (ψ s) (ψ t)) :
    AbsolutelyContinuousOnInterval φ a b := by
  rw [absolutelyContinuousOnInterval_iff] at hψ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hψ (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have h1 := hδ' E hE hlen
  calc ∑ i ∈ Finset.range E.1, dist (φ (E.2 i).1) (φ (E.2 i).2)
      ≤ ∑ i ∈ Finset.range E.1, C * dist (ψ (E.2 i).1) (ψ (E.2 i).2) :=
        Finset.sum_le_sum fun i hi => hd _ (hE.1 i hi).1 _ (hE.1 i hi).2
    _ = C * ∑ i ∈ Finset.range E.1, dist (ψ (E.2 i).1) (ψ (E.2 i).2) := by rw [Finset.mul_sum]
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h1.le hC
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

/-- An AC real function with an a.e. derivative is the primitive of it. -/
lemma isPrim_of_ac {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval φ a b)
    (hd : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt φ (φ' t) t) (hφ' : IntegrableOn φ' (Icc a b)) :
    IsPrim φ φ' a b := by
  refine ⟨hφ', fun s hs t ht => ?_⟩
  have hsub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hab]; exact uIcc_subset_Icc hs ht
  have hac' := hac.mono hsub
  rw [← hac'.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hna : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hd, hna, hnb] with x hx h1 h2 hxI
  have hx' : x ∈ uIcc a b := hsub (uIoc_subset_uIcc hxI)
  rw [uIcc_of_le hab] at hx'
  exact (hx ⟨lt_of_le_of_ne hx'.1 (Ne.symm h1), lt_of_le_of_ne hx'.2 h2⟩).deriv

section bilin
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

lemma acOn_primNorm {f' : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f' (Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in a..t, ‖f' r‖) a b := by
  have hI : IntervalIntegrable (fun r => ‖f' r‖) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact hf.norm
  exact hI.absolutelyContinuousOnInterval_intervalIntegral (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)

lemma primNorm_sub {f' : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f' (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ r in a..t, ‖f' r‖) - ∫ r in a..s, ‖f' r‖ = ∫ r in s..t, ‖f' r‖ := by
  have hI : ∀ x ∈ Icc a b, IntervalIntegrable (fun r => ‖f' r‖) volume a x := by
    intro x hx
    refine IntegrableOn.intervalIntegrable (f := fun r => ‖f' r‖) ((hf.mono_set ?_).norm)
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  rw [intervalIntegral.integral_interval_sub_left (hI t ht) (hI s hs)]

/-- Product rule for primitives under a continuous bilinear map. -/
theorem IsPrim.bilin (B : X →L[ℝ] Y →L[ℝ] ℝ) {f f' : ℝ → X} {g g' : ℝ → Y} {a b : ℝ}
    (hab : a ≤ b) (hf : IsPrim f f' a b) (hg : IsPrim g g' a b) :
    IsPrim (fun t => B (f t) (g t)) (fun t => B (f' t) (g t) + B (f t) (g' t)) a b := by
  have hfc := hf.continuousOn
  have hgc := hg.continuousOn
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf a ⟨le_rfl, hab⟩)
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg a ⟨le_rfl, hab⟩)
  -- integrability of the derivative
  have hint : IntegrableOn (fun t => B (f' t) (g t) + B (f t) (g' t)) (Icc a b) := by
    have m1 : AEStronglyMeasurable (fun t => B (f' t) (g t)) (volume.restrict (Icc a b)) :=
      B.continuous₂.comp_aestronglyMeasurable₂ hf.1.aestronglyMeasurable
        (hgc.aestronglyMeasurable measurableSet_Icc)
    have m2 : AEStronglyMeasurable (fun t => B (f t) (g' t)) (volume.restrict (Icc a b)) :=
      B.continuous₂.comp_aestronglyMeasurable₂ (hfc.aestronglyMeasurable measurableSet_Icc)
        hg.1.aestronglyMeasurable
    refine Integrable.add ?_ ?_
    · refine (hf.1.norm.const_mul (‖B‖ * Cg)).mono' m1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      calc ‖B (f' t) (g t)‖ ≤ ‖B (f' t)‖ * ‖g t‖ := (B (f' t)).le_opNorm _
        _ ≤ ‖B‖ * ‖f' t‖ * Cg := mul_le_mul (B.le_opNorm _) (hCg t ht) (norm_nonneg _)
            (by positivity)
        _ = ‖B‖ * Cg * ‖f' t‖ := by ring
    · refine (hg.1.norm.const_mul (‖B‖ * Cf)).mono' m2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      calc ‖B (f t) (g' t)‖ ≤ ‖B (f t)‖ * ‖g' t‖ := (B (f t)).le_opNorm _
        _ ≤ ‖B‖ * ‖f t‖ * ‖g' t‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖B‖ * Cf * ‖g' t‖ := by gcongr; exact hCf t ht
  refine isPrim_of_ac hab ?_ ?_ hint
  · -- absolute continuity by domination
    set ψ : ℝ → ℝ := fun t => (∫ r in a..t, ‖f' r‖) + ∫ r in a..t, ‖g' r‖
    have hψ : AbsolutelyContinuousOnInterval ψ a b :=
      (acOn_primNorm hab hf.1).add (acOn_primNorm hab hg.1)
    refine ac_of_dominated (C := ‖B‖ * (Cf + Cg)) (by positivity) hψ ?_
    rw [uIcc_of_le hab]
    have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        dist (B (f s) (g s)) (B (f t) (g t)) ≤ ‖B‖ * (Cf + Cg) * dist (ψ s) (ψ t) := by
      intro s hs t ht hst
      have e1 := hf.norm_sub_le hs ht hst
      have e2 := hg.norm_sub_le hs ht hst
      have hψst : ψ t - ψ s = (∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖ := by
        simp only [ψ]
        rw [← primNorm_sub hab hf.1 hs ht, ← primNorm_sub hab hg.1 hs ht]; ring
      have i1 : 0 ≤ ∫ r in s..t, ‖f' r‖ := intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
      have i2 : 0 ≤ ∫ r in s..t, ‖g' r‖ := intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
      have hdψ : dist (ψ s) (ψ t) = (∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith), hψst]
      rw [hdψ, dist_eq_norm, Real.norm_eq_abs]
      have hsplit : B (f s) (g s) - B (f t) (g t) =
          B (f s - f t) (g s) + B (f t) (g s - g t) := by
        simp only [map_sub, sub_apply]; ring
      rw [hsplit]
      have b1 : |B (f s - f t) (g s)| ≤ ‖B‖ * ‖f t - f s‖ * Cg := by
        rw [← Real.norm_eq_abs]
        calc ‖B (f s - f t) (g s)‖ ≤ ‖B (f s - f t)‖ * ‖g s‖ := (B _).le_opNorm _
          _ ≤ ‖B‖ * ‖f s - f t‖ * Cg := mul_le_mul (B.le_opNorm _) (hCg s hs) (norm_nonneg _)
              (by positivity)
          _ = ‖B‖ * ‖f t - f s‖ * Cg := by rw [norm_sub_rev]
      have b2 : |B (f t) (g s - g t)| ≤ ‖B‖ * Cf * ‖g t - g s‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖B (f t) (g s - g t)‖ ≤ ‖B (f t)‖ * ‖g s - g t‖ := (B _).le_opNorm _
          _ ≤ ‖B‖ * ‖f t‖ * ‖g s - g t‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _)
              (norm_nonneg _)
          _ ≤ ‖B‖ * Cf * ‖g s - g t‖ := by gcongr; exact hCf t ht
          _ = ‖B‖ * Cf * ‖g t - g s‖ := by rw [norm_sub_rev]
      have hB := norm_nonneg B
      calc |B (f s - f t) (g s) + B (f t) (g s - g t)|
          ≤ |B (f s - f t) (g s)| + |B (f t) (g s - g t)| := abs_add_le _ _
        _ ≤ ‖B‖ * ‖f t - f s‖ * Cg + ‖B‖ * Cf * ‖g t - g s‖ := add_le_add b1 b2
        _ ≤ ‖B‖ * (∫ r in s..t, ‖f' r‖) * Cg + ‖B‖ * Cf * (∫ r in s..t, ‖g' r‖) := by
            gcongr
        _ ≤ ‖B‖ * (Cf + Cg) * ((∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖) := by
            nlinarith [mul_nonneg hB i1, mul_nonneg hB i2, mul_nonneg (mul_nonneg hB i1) hCf0,
              mul_nonneg (mul_nonneg hB i2) hCg0]
    intro s hs t ht
    rcases le_total s t with hst | hst
    · exact key s hs t ht hst
    · rw [dist_comm, dist_comm (ψ s)]; exact key t ht s hs hst
  · filter_upwards [hf.hasDerivAt_ae, hg.hasDerivAt_ae] with t h1 h2 ht
    have := ((B.hasFDerivAt.comp_hasDerivAt t (h1 ht))).clm_apply (h2 ht)
    simpa [add_comm] using this

end bilin

/-! ## Carathéodory measurability -/

section cara
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma measurable_cara (B : ℝ → V →L[ℝ] W →L[ℝ] ℝ) (hB : ∀ x y, Measurable (fun t => B t x y))
    {f : ℝ → V} {g : ℝ → W} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    Measurable (fun t => B t (f t) (g t)) := by
  have hn : ∀ n, Measurable (fun t => B t ((hf.approx n).pair (hg.approx n) t).1
      ((hf.approx n).pair (hg.approx n) t).2) := fun n =>
    SimpleFunc.measurable_bind ((hf.approx n).pair (hg.approx n)) (fun p t => B t p.1 p.2)
      (fun p => hB p.1 p.2)
  refine measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun t => ?_)
  simp only [SimpleFunc.pair_apply]
  have h1 := hf.tendsto_approx t
  have h2 := hg.tendsto_approx t
  exact ((B t).continuous₂.tendsto (f t, g t)).comp (h1.prodMk_nhds h2)

lemma aesm_cara (B : ℝ → V →L[ℝ] W →L[ℝ] ℝ) (hB : ∀ x y, Measurable (fun t => B t x y))
    {μ : Measure ℝ} {f : ℝ → V} {g : ℝ → W} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (fun t => B t (f t) (g t)) μ := by
  have h := (measurable_cara B hB hf.stronglyMeasurable_mk hg.stronglyMeasurable_mk).aestronglyMeasurable
    (μ := μ)
  refine h.congr ?_
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with t h1 h2
  rw [h1, h2]

end cara

/-! ## Time-dependent forms -/

section form
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {T M : ℝ} (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ)

lemma form_lip (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x y : V) :
    |A t x y - A s x y| ≤ M * |t - s| * ‖x‖ * ‖y‖ := by
  rw [hftc x y s hs t ht, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun r => A' r x y) (C := M * ‖x‖ * ‖y‖) (fun r hr => by
      rw [Real.norm_eq_abs]
      refine hA'M r ?_ x y
      rcases le_total s t with hst | hst
      · rw [uIoc_of_le hst] at hr; exact ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
      · rw [uIoc_of_ge hst] at hr; exact ⟨ht.1.trans hr.1.le, hr.2.trans hs.2⟩)
  calc _ ≤ M * ‖x‖ * ‖y‖ * |t - s| := h
    _ = M * |t - s| * ‖x‖ * ‖y‖ := by ring

/-- The bilinear bound for differences: `|(A t - A s)(x, y)| ≤ M |t-s| ‖x‖ ‖y‖`, uniform. -/
lemma form_lip_cont (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (x y : V) : ContinuousOn (fun t => A t x y) (Icc 0 T) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / ((|M| + 1) * (‖x‖ * ‖y‖ + 1)), by positivity, fun s hs hst => ?_⟩
  rw [Real.dist_eq]
  have h := form_lip A A' hA'M hftc ht hs x y
  have hxy : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  have e1 : |s - t| < ε / ((|M| + 1) * (‖x‖ * ‖y‖ + 1)) := by rwa [Real.dist_eq] at hst
  have e2 : M * |s - t| * ‖x‖ * ‖y‖ ≤ (|M| + 1) * (‖x‖ * ‖y‖ + 1) * |s - t| := by
    have : M ≤ |M| + 1 := (le_abs_self M).trans (by linarith)
    have hst0 := abs_nonneg (s - t)
    nlinarith [mul_nonneg hst0 hxy, mul_nonneg (abs_nonneg M) hst0, mul_nonneg (mul_nonneg (abs_nonneg M) hst0) hxy]
  calc |A s x y - A t x y| ≤ M * |s - t| * ‖x‖ * ‖y‖ := h
    _ ≤ (|M| + 1) * (‖x‖ * ‖y‖ + 1) * |s - t| := e2
    _ < (|M| + 1) * (‖x‖ * ‖y‖ + 1) * (ε / ((|M| + 1) * (‖x‖ * ‖y‖ + 1))) := by gcongr
    _ = ε := by field_simp

lemma form_sub_bilin (B C : V →L[ℝ] V →L[ℝ] ℝ) (x y x' y' : V) :
    (B x y - C x y) - (B x' y' - C x' y') =
      (B (x - x') y - C (x - x') y) + (B x' (y - y') - C x' (y - y')) := by
  simp only [map_sub, sub_apply]; ring

lemma form_isPrim (hT : 0 ≤ T) (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (x y : V) : IsPrim (fun t => A t x y) (fun t => A' t x y) 0 T := by
  refine ⟨?_, hftc x y⟩
  refine Measure.integrableOn_of_bounded (M := M * ‖x‖ * ‖y‖) (by simp)
    (hmeas x y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]; exact hA'M t ht x y

lemma form_deriv_ae [TopologicalSpace.SeparableSpace V]
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y) :
    ∀ᵐ t, t ∈ Ioo 0 T → ∀ x y, HasDerivAt (fun s => A s x y) (A' t x y) t := by
  rcases le_or_gt T 0 with hT | hT
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hT)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  have hD : ∀ᵐ t, ∀ x ∈ D, ∀ y ∈ D, t ∈ Ioo 0 T → HasDerivAt (fun s => A s x y) (A' t x y) t := by
    rw [ae_ball_iff hDc]; intro x hx; rw [ae_ball_iff hDc]; intro y hy
    exact (form_isPrim A A' hT.le hA'M hmeas hftc x y).hasDerivAt_ae
  filter_upwards [hD] with t ht htI x y
  have htI' : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  set κ0 := 3 * (|M| + 1) * (‖x‖ + ‖y‖ + 2) with hκ0
  have hκ0p : 0 < κ0 := by positivity
  set η := min 1 (ε / κ0) with hη
  have hηp : 0 < η := lt_min one_pos (div_pos hε hκ0p)
  obtain ⟨x', hx'D, hxx'⟩ : ∃ x' ∈ D, dist x x' < η := hDd.exists_dist_lt x hηp
  obtain ⟨y', hy'D, hyy'⟩ : ∃ y' ∈ D, dist y y' < η := hDd.exists_dist_lt y hηp
  rw [dist_eq_norm] at hxx' hyy'
  have hx'n : ‖x'‖ ≤ ‖x‖ + 1 := by
    have := norm_le_norm_add_norm_sub' x' x
    have h2 : ‖x' - x‖ < 1 := by rw [norm_sub_rev]; exact hxx'.trans_le (min_le_left _ _)
    linarith [norm_sub_rev x' x]
  set κ := |M| * (η * ‖y‖ + (‖x‖ + 1) * η) with hκ
  have hκε : κ < ε / 3 := by
    have h1 : η ≤ ε / κ0 := min_le_right _ _
    have h2 : κ ≤ |M| * (ε / κ0) * (‖y‖ + ‖x‖ + 1) := by
      rw [hκ]; have := abs_nonneg M
      have : η * ‖y‖ + (‖x‖ + 1) * η = η * (‖y‖ + ‖x‖ + 1) := by ring
      rw [this, ← mul_assoc]; gcongr
    have h3 : |M| * (ε / κ0) * (‖y‖ + ‖x‖ + 1) < ε / 3 := by
      rw [hκ0]
      have hM1 : |M| < |M| + 1 := by linarith
      have hxy : ‖y‖ + ‖x‖ + 1 < ‖x‖ + ‖y‖ + 2 := by linarith
      rw [show |M| * (ε / (3 * (|M| + 1) * (‖x‖ + ‖y‖ + 2))) * (‖y‖ + ‖x‖ + 1)
          = (ε / 3) * (|M| * (‖y‖ + ‖x‖ + 1) / ((|M| + 1) * (‖x‖ + ‖y‖ + 2))) by
            field_simp]
      have : |M| * (‖y‖ + ‖x‖ + 1) / ((|M| + 1) * (‖x‖ + ‖y‖ + 2)) < 1 := by
        rw [div_lt_one (by positivity)]
        have := abs_nonneg M
        nlinarith [norm_nonneg x, norm_nonneg y]
      nlinarith
    linarith
  -- the middle term
  have hmid := ht x' hx'D y' hy'D htI
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds] at hmid
  have hev := hmid (ε / 3) (by positivity)
  have hnear : ∀ᶠ s in 𝓝[≠] t, s ∈ Icc 0 T :=
    nhdsWithin_le_nhds (Icc_mem_nhds htI.1 htI.2)
  filter_upwards [hev, hnear, self_mem_nhdsWithin] with s hs1 hs2 hs3
  rw [Real.dist_eq] at hs1 ⊢
  simp only [slope_def_field] at hs1 ⊢
  have hst : s - t ≠ 0 := sub_ne_zero.2 hs3
  -- difference of slopes
  have hdiff : |(A s x y - A t x y) / (s - t) - (A s x' y' - A t x' y') / (s - t)| ≤ κ := by
    rw [← sub_div, form_sub_bilin, abs_div]
    rw [div_le_iff₀ (abs_pos.2 hst)]
    have e1 := form_lip A A' hA'M hftc htI' hs2 (x - x') y
    have e2 := form_lip A A' hA'M hftc htI' hs2 x' (y - y')
    have hMa : M ≤ |M| := le_abs_self M
    have hsa := abs_nonneg (s - t)
    calc |A s (x - x') y - A t (x - x') y + (A s x' (y - y') - A t x' (y - y'))|
        ≤ |A s (x - x') y - A t (x - x') y| + |A s x' (y - y') - A t x' (y - y')| := abs_add_le _ _
      _ ≤ M * |s - t| * ‖x - x'‖ * ‖y‖ + M * |s - t| * ‖x'‖ * ‖y - y'‖ := add_le_add e1 e2
      _ ≤ |M| * |s - t| * η * ‖y‖ + |M| * |s - t| * (‖x‖ + 1) * η := by
          have h1 : M * |s - t| ≤ |M| * |s - t| := mul_le_mul_of_nonneg_right hMa hsa
          have h2 : 0 ≤ |M| * |s - t| := by positivity
          gcongr
      _ = κ * |s - t| := by rw [hκ]; ring
  have hA't : |A' t x' y' - A' t x y| ≤ κ := by
    have e : A' t x' y' - A' t x y = -(A' t (x - x') y + A' t x' (y - y')) := by
      simp only [map_sub, sub_apply]; ring
    rw [e, abs_neg]
    have e1 := hA'M t htI' (x - x') y
    have e2 := hA'M t htI' x' (y - y')
    have hMa : M ≤ |M| := le_abs_self M
    calc |A' t (x - x') y + A' t x' (y - y')| ≤ |A' t (x - x') y| + |A' t x' (y - y')| :=
          abs_add_le _ _
      _ ≤ M * ‖x - x'‖ * ‖y‖ + M * ‖x'‖ * ‖y - y'‖ := add_le_add e1 e2
      _ ≤ |M| * η * ‖y‖ + |M| * (‖x‖ + 1) * η := by gcongr
      _ = κ := by rw [hκ]; ring
  have := abs_sub_le ((A s x y - A t x y) / (s - t)) ((A s x' y' - A t x' y') / (s - t)) (A' t x y)
  have := abs_sub_le ((A s x' y' - A t x' y') / (s - t)) (A' t x' y') (A' t x y)
  linarith

/-- The form clamped to `[0, T]`: continuous in time everywhere, equal to `A` on `[0, T]`. -/
noncomputable def clampF (hT : 0 ≤ T) (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ := A (projIcc 0 T hT t)

lemma clampF_eq (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) : clampF A hT t = A t := by
  simp [clampF, projIcc_of_mem hT ht]

lemma clampF_meas (hT : 0 ≤ T) (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (x y : V) : Measurable (fun t => clampF A hT t x y) := by
  have hc := form_lip_cont A A' hA'M hftc x y
  have : Continuous (fun t => clampF A hT t x y) := by
    simp only [clampF]
    exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => Subtype.mem _)
  exact this.measurable

/-- `t ↦ A t (f t) (g t)` is a.e.-strongly measurable on subsets of `[0, T]`. -/
lemma form_aesm (hT : 0 ≤ T) (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    {S : Set ℝ} (hS : MeasurableSet S) (hST : S ⊆ Icc 0 T) {f g : ℝ → V}
    (hf : AEStronglyMeasurable f (volume.restrict S)) (hg : AEStronglyMeasurable g (volume.restrict S)) :
    AEStronglyMeasurable (fun t => A t (f t) (g t)) (volume.restrict S) := by
  have h := aesm_cara (clampF A hT) (clampF_meas A A' hT hA'M hftc) hf hg
  refine h.congr ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  rw [clampF_eq A hT (hST ht)]

set_option maxHeartbeats 1000000 in
/-- Product rule for a time-dependent form. -/
theorem IsPrim.form [TopologicalSpace.SeparableSpace V]
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T) {f f' g g' : ℝ → V}
    (hf : IsPrim f f' a b) (hg : IsPrim g g' a b) :
    IsPrim (fun t => A t (f t) (g t))
      (fun t => A' t (f t) (g t) + A t (f' t) (g t) + A t (f t) (g' t)) a b := by
  have hT : 0 ≤ T := (hsub ⟨le_rfl, hab⟩).1.trans (hab.trans (hsub ⟨hab, le_rfl⟩).2)
  have hfc := hf.continuousOn
  have hgc := hg.continuousOn
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf a ⟨le_rfl, hab⟩)
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg a ⟨le_rfl, hab⟩)
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hAM' : ∀ t ∈ Icc a b, ∀ x y, |A t x y| ≤ |M| * ‖x‖ * ‖y‖ := fun t ht x y =>
    (hAM t (hsub ht) x y).trans (by gcongr; exact le_abs_self M)
  have hA'M' : ∀ t ∈ Icc a b, ∀ x y, |A' t x y| ≤ |M| * ‖x‖ * ‖y‖ := fun t ht x y =>
    (hA'M t (hsub ht) x y).trans (by gcongr; exact le_abs_self M)
  have hfm : AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
    hfc.aestronglyMeasurable measurableSet_Icc
  have hgm : AEStronglyMeasurable g (volume.restrict (Icc a b)) :=
    hgc.aestronglyMeasurable measurableSet_Icc
  -- integrability of the derivative
  have hint : IntegrableOn (fun t => A' t (f t) (g t) + A t (f' t) (g t) + A t (f t) (g' t))
      (Icc a b) := by
    have m0 : AEStronglyMeasurable (fun t => A' t (f t) (g t)) (volume.restrict (Icc a b)) :=
      aesm_cara A' hmeas hfm hgm
    have m1 := form_aesm A A' hT hA'M hftc measurableSet_Icc hsub hf.1.aestronglyMeasurable hgm
    have m2 := form_aesm A A' hT hA'M hftc measurableSet_Icc hsub hfm hg.1.aestronglyMeasurable
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · refine (integrable_const (|M| * Cf * Cg)).mono' m0 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      refine (hA'M' t ht _ _).trans ?_
      gcongr
      · exact hCf t ht
      · exact hCg t ht
    · refine (hf.1.norm.const_mul (|M| * Cg)).mono' m1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      refine (hAM' t ht _ _).trans ?_
      have := hCg t ht
      calc |M| * ‖f' t‖ * ‖g t‖ ≤ |M| * ‖f' t‖ * Cg := by gcongr
        _ = |M| * Cg * ‖f' t‖ := by ring
    · refine (hg.1.norm.const_mul (|M| * Cf)).mono' m2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      refine (hAM' t ht _ _).trans ?_
      have := hCf t ht
      calc |M| * ‖f t‖ * ‖g' t‖ ≤ |M| * Cf * ‖g' t‖ := by gcongr
        _ = |M| * Cf * ‖g' t‖ := rfl
  refine isPrim_of_ac hab ?_ ?_ hint
  · set ψ : ℝ → ℝ := fun t => t + ((∫ r in a..t, ‖f' r‖) + ∫ r in a..t, ‖g' r‖)
    have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) a b :=
      (LipschitzWith.id.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    have hψ : AbsolutelyContinuousOnInterval ψ a b :=
      hid.add ((acOn_primNorm hab hf.1).add (acOn_primNorm hab hg.1))
    refine ac_of_dominated (C := |M| * (Cf * Cg + Cf + Cg)) (by positivity) hψ ?_
    rw [uIcc_of_le hab]
    have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        dist (A s (f s) (g s)) (A t (f t) (g t)) ≤ |M| * (Cf * Cg + Cf + Cg) * dist (ψ s) (ψ t) := by
      intro s hs t ht hst
      have e1 := hf.norm_sub_le hs ht hst
      have e2 := hg.norm_sub_le hs ht hst
      have i1 : 0 ≤ ∫ r in s..t, ‖f' r‖ := intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
      have i2 : 0 ≤ ∫ r in s..t, ‖g' r‖ := intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
      have hψst : ψ t - ψ s = (t - s) + ((∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖) := by
        simp only [ψ]
        rw [← primNorm_sub hab hf.1 hs ht, ← primNorm_sub hab hg.1 hs ht]; ring
      have hdψ : dist (ψ s) (ψ t) = (t - s) + ((∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖) := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith), hψst]
      rw [hdψ, dist_eq_norm, Real.norm_eq_abs]
      have hsplit : A s (f s) (g s) - A t (f t) (g t) =
          (A s (f s) (g s) - A t (f s) (g s)) + (A t (f s - f t) (g s) + A t (f t) (g s - g t)) := by
        simp only [map_sub, sub_apply]; ring
      rw [hsplit]
      have b0 : |A s (f s) (g s) - A t (f s) (g s)| ≤ |M| * (t - s) * Cf * Cg := by
        have := form_lip A A' hA'M hftc (hsub ht) (hsub hs) (f s) (g s)
        refine this.trans ?_
        have hts : |s - t| = t - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [hts]
        have hMa : M ≤ |M| := le_abs_self M
        have hfs := hCf s hs; have hgs := hCg s hs
        have h0 : 0 ≤ t - s := by linarith
        calc M * (t - s) * ‖f s‖ * ‖g s‖ ≤ |M| * (t - s) * ‖f s‖ * ‖g s‖ := by gcongr
          _ ≤ |M| * (t - s) * Cf * Cg := by gcongr
      have b1 : |A t (f s - f t) (g s)| ≤ |M| * (∫ r in s..t, ‖f' r‖) * Cg := by
        refine (hAM' t ht _ _).trans ?_
        rw [norm_sub_rev]
        gcongr
        exact hCg s hs
      have b2 : |A t (f t) (g s - g t)| ≤ |M| * Cf * (∫ r in s..t, ‖g' r‖) := by
        refine (hAM' t ht _ _).trans ?_
        rw [norm_sub_rev]
        gcongr
        exact hCf t ht
      have h0 : 0 ≤ t - s := by linarith
      calc |A s (f s) (g s) - A t (f s) (g s) + (A t (f s - f t) (g s) + A t (f t) (g s - g t))|
          ≤ |A s (f s) (g s) - A t (f s) (g s)| + (|A t (f s - f t) (g s)| + |A t (f t) (g s - g t)|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ |M| * (t - s) * Cf * Cg + (|M| * (∫ r in s..t, ‖f' r‖) * Cg +
              |M| * Cf * (∫ r in s..t, ‖g' r‖)) := add_le_add b0 (add_le_add b1 b2)
        _ ≤ |M| * (Cf * Cg + Cf + Cg) * ((t - s) + ((∫ r in s..t, ‖f' r‖) + ∫ r in s..t, ‖g' r‖)) := by
            have := mul_nonneg hM0 h0
            nlinarith [mul_nonneg (mul_nonneg hM0 i1) hCg0, mul_nonneg (mul_nonneg hM0 i2) hCf0,
              mul_nonneg (mul_nonneg hM0 i1) hCf0, mul_nonneg (mul_nonneg hM0 i2) hCg0,
              mul_nonneg (mul_nonneg hM0 h0) hCf0, mul_nonneg (mul_nonneg hM0 h0) hCg0,
              mul_nonneg (mul_nonneg hM0 i1) (mul_nonneg hCf0 hCg0),
              mul_nonneg (mul_nonneg hM0 h0) (mul_nonneg hCf0 hCg0), mul_nonneg hM0 i1,
              mul_nonneg hM0 i2]
    intro s hs t ht
    rcases le_total s t with hst | hst
    · exact key s hs t ht hst
    · rw [dist_comm, dist_comm (ψ s)]; exact key t ht s hs hst
  · have hsubIoo : Ioo a b ⊆ Ioo 0 T := fun t ht =>
      ⟨(hsub ⟨le_rfl, hab⟩).1.trans_lt ht.1, ht.2.trans_le (hsub ⟨hab, le_rfl⟩).2⟩
    filter_upwards [hf.hasDerivAt_ae, hg.hasDerivAt_ae,
      form_deriv_ae A A' hA'M hmeas hftc] with t h1 h2 h3 ht
    have hf1 := h1 ht
    have hg1 := h2 ht
    have hA1 := h3 (hsubIoo ht)
    have htI : t ∈ Icc 0 T := hsub (Ioo_subset_Icc_self ht)
    -- second part: fixed form
    have hB : HasDerivAt (fun s => A t (f s) (g s)) (A t (f' t) (g t) + A t (f t) (g' t)) t := by
      have := (((A t).hasFDerivAt.comp_hasDerivAt t hf1)).clm_apply hg1
      simpa [add_comm] using this
    -- first part
    have hC : HasDerivAt (fun s => A s (f s) (g s) - A t (f s) (g s)) (A' t (f t) (g t)) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hlim1 : Tendsto (fun s => slope (fun s => A s (f t) (g t)) t s) (𝓝[≠] t)
          (𝓝 (A' t (f t) (g t))) := (hA1 (f t) (g t)).tendsto_slope
      have hfcont : ContinuousAt f t := hf1.continuousAt
      have hgcont : ContinuousAt g t := hg1.continuousAt
      have hsmall : Tendsto (fun s => slope (fun s => A s (f s) (g s) - A t (f s) (g s)) t s -
          slope (fun s => A s (f t) (g t)) t s) (𝓝[≠] t) (𝓝 0) := by
        -- bound by |M| (‖f s - f t‖ ‖g s‖ + ‖f t‖ ‖g s - g t‖)
        have hb : Tendsto (fun s => |M| * (‖f s - f t‖ * ‖g s‖ + ‖f t‖ * ‖g s - g t‖)) (𝓝[≠] t)
            (𝓝 0) := by
          have e1 : Tendsto (fun s => ‖f s - f t‖) (𝓝 t) (𝓝 0) := by
            have := (hfcont.sub_const (f t)).norm; simpa using this
          have e2 : Tendsto (fun s => ‖g s - g t‖) (𝓝 t) (𝓝 0) := by
            have := (hgcont.sub_const (g t)).norm; simpa using this
          have e3 : Tendsto (fun s => ‖g s‖) (𝓝 t) (𝓝 ‖g t‖) := hgcont.norm
          have := ((e1.mul e3).add ((tendsto_const_nhds (x := ‖f t‖)).mul e2)).const_mul |M|
          simp only [zero_mul, mul_zero, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hb
        have hnear : ∀ᶠ s in 𝓝[≠] t, s ∈ Icc 0 T :=
          nhdsWithin_le_nhds (Icc_mem_nhds (hsubIoo ht).1 (hsubIoo ht).2)
        filter_upwards [hnear, self_mem_nhdsWithin] with s hs hst
        have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
        simp only [slope_def_field, Real.norm_eq_abs]
        rw [show (A s (f s) (g s) - A t (f s) (g s) - (A t (f t) (g t) - A t (f t) (g t))) / (s - t) -
            (A s (f t) (g t) - A t (f t) (g t)) / (s - t) =
            ((A s (f s) (g s) - A t (f s) (g s)) - (A s (f t) (g t) - A t (f t) (g t))) / (s - t) by
            ring]
        rw [form_sub_bilin, abs_div, div_le_iff₀ (abs_pos.2 hst')]
        have e1 := form_lip A A' hA'M hftc htI hs (f s - f t) (g s)
        have e2 := form_lip A A' hA'M hftc htI hs (f t) (g s - g t)
        have hMa : M ≤ |M| := le_abs_self M
        have hsa := abs_nonneg (s - t)
        calc |A s (f s - f t) (g s) - A t (f s - f t) (g s) + (A s (f t) (g s - g t) - A t (f t) (g s - g t))|
            ≤ |A s (f s - f t) (g s) - A t (f s - f t) (g s)| +
              |A s (f t) (g s - g t) - A t (f t) (g s - g t)| := abs_add_le _ _
          _ ≤ M * |s - t| * ‖f s - f t‖ * ‖g s‖ + M * |s - t| * ‖f t‖ * ‖g s - g t‖ :=
              add_le_add e1 e2
          _ ≤ |M| * |s - t| * ‖f s - f t‖ * ‖g s‖ + |M| * |s - t| * ‖f t‖ * ‖g s - g t‖ := by
              gcongr
          _ = |M| * (‖f s - f t‖ * ‖g s‖ + ‖f t‖ * ‖g s - g t‖) * |s - t| := by ring
      have := hlim1.add hsmall
      simp only [add_zero, add_sub_cancel] at this
      exact this
    have := hC.add hB
    rw [show A' t (f t) (g t) + A t (f' t) (g t) + A t (f t) (g' t) =
      A' t (f t) (g t) + (A t (f' t) (g t) + A t (f t) (g' t)) by ring]
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp

end form

end HypW

-- ===== Stek =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

lemma eLpNorm_shift {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f volume) (ρ : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun t => f (t + ρ)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume ρ)

lemma memLp_shift {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {p : ℝ≥0∞}
    (hf : MemLp f p volume) (ρ : ℝ) : MemLp (fun t => f (t + ρ)) p volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume ρ)

/-- Translation is continuous in `L²` for compactly supported continuous functions. -/
lemma trans_small_cs {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} (hgs : HasCompactSupport g)
    (hgc : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), eLpNorm (fun t => g (t + ρ) - g t) 2 volume ≤ ENNReal.ofReal ε := by
  obtain ⟨R0, hR0⟩ := hgs.isCompact.isBounded.subset_closedBall (0:ℝ)
  set R : ℝ := |R0| + 1 with hR
  have hRpos : 0 < R := by positivity
  have hsub : tsupport g ⊆ Icc (-R) R := by
    intro x hx
    have := hR0 hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have h1 : R0 ≤ |R0| := le_abs_self _
    have h2 : -|R0| ≤ R0 := neg_abs_le _
    have := abs_le.1 this
    constructor <;> linarith [this.1, this.2]
  have hK : (volume (Icc (-(R+1)) (R+1))) = ENNReal.ofReal (2 * R + 2) := by
    rw [Real.volume_Icc]; congr 1; ring
  have hsqpos : 0 < Real.sqrt (2 * R + 2) := Real.sqrt_pos.2 (by positivity)
  set η : ℝ := ε / Real.sqrt (2 * R + 2) with hη
  have hηpos : 0 < η := div_pos hε hsqpos
  have huc := hgs.uniformContinuous_of_continuous hgc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc η hηpos
  have hev : ∀ᶠ ρ in 𝓝 (0:ℝ), |ρ| < min δ 1 := by
    have : Metric.ball (0:ℝ) (min δ 1) ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ (lt_min hδ one_pos)
    filter_upwards [this] with ρ hρ
    simpa [Real.dist_eq] using hρ
  filter_upwards [hev] with ρ hρ
  have hρδ : |ρ| < δ := lt_of_lt_of_le hρ (min_le_left _ _)
  have hρ1 : |ρ| < 1 := lt_of_lt_of_le hρ (min_le_right _ _)
  have hsupp : Function.support (fun t => g (t + ρ) - g t) ⊆ Icc (-(R+1)) (R+1) := by
    intro t ht
    by_contra hnot
    apply ht
    simp only
    have h1 : g t = 0 := by
      by_contra h
      have : t ∈ tsupport g := subset_tsupport _ h
      have := hsub this
      apply hnot
      constructor <;> linarith [this.1, this.2]
    have h2 : g (t + ρ) = 0 := by
      by_contra h
      have : t + ρ ∈ tsupport g := subset_tsupport _ h
      have h3 := hsub this
      have h4 := abs_lt.1 hρ1
      apply hnot
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    rw [h1, h2, sub_zero]
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  have hbd : ∀ᵐ t ∂(volume.restrict (Icc (-(R+1)) (R+1))), ‖g (t + ρ) - g t‖ ≤ η := by
    refine Filter.Eventually.of_forall fun t => ?_
    have := hδ' (a := t + ρ) (b := t) (by rw [Real.dist_eq]; simpa using hρδ)
    rw [dist_eq_norm] at this
    exact this.le
  refine (eLpNorm_le_of_ae_bound hbd).trans ?_
  rw [Measure.restrict_apply_univ, hK]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [show (2:ℝ)⁻¹ = (2:ℝ)⁻¹ from rfl]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (2:ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact (by rw [hη]; field_simp : Real.sqrt (2 * R + 2) * η = ε).le

/-- Continuity of translation in `L²(ℝ; E)`. -/
lemma trans_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    (hF : MemLp F 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), eLpNorm (fun t => F (t + ρ) - F t) 2 volume ≤ ENNReal.ofReal ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hgs, hgF, hgc, hgm⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.2 hε3).ne'
  filter_upwards [trans_small_cs hgs hgc hε3] with ρ hρ
  have e1 : (fun t => F (t + ρ) - F t) =
      fun t => ((F - g) (t + ρ)) + (g (t + ρ) - g t) + (g - F) t := by
    funext t; simp only [Pi.sub_apply]; abel
  have hFg : MemLp (F - g) 2 volume := hF.sub hgm
  have hgF' : MemLp (g - F) 2 volume := hgm.sub hF
  have m1 : MemLp (fun t => (F - g) (t + ρ)) 2 volume := memLp_shift hFg ρ
  have m2 : MemLp (fun t => g (t + ρ) - g t) 2 volume := (memLp_shift hgm ρ).sub hgm
  have n1 : eLpNorm (fun t => (F - g) (t + ρ)) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    rw [eLpNorm_shift hFg.1 ρ]; exact hgF
  have n3 : eLpNorm (g - F) 2 volume ≤ ENNReal.ofReal (ε / 3) := by
    rw [← eLpNorm_neg]; simpa using hgF
  rw [e1]
  calc eLpNorm (fun t => ((F - g) (t + ρ)) + (g (t + ρ) - g t) + (g - F) t) 2 volume
      ≤ eLpNorm (fun t => ((F - g) (t + ρ)) + (g (t + ρ) - g t)) 2 volume + eLpNorm (g - F) 2 volume :=
        eLpNorm_add_le (m1.1.add m2.1) hgF'.1 (by norm_num)
    _ ≤ (eLpNorm (fun t => (F - g) (t + ρ)) 2 volume + eLpNorm (fun t => g (t + ρ) - g t) 2 volume)
          + eLpNorm (g - F) 2 volume := by
        gcongr; exact eLpNorm_add_le m1.1 m2.1 (by norm_num)
    _ ≤ (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) + ENNReal.ofReal (ε / 3) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
        congr 1; ring


section S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Steklov average. -/
noncomputable def stek (F : ℝ → E) (h t : ℝ) : E := h⁻¹ • ∫ r in t..t + h, F r

lemma stek_sub {F : ℝ → E} (hFi : Integrable F volume) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    stek F h t - F t = ∫ θ in (0:ℝ)..1, (F (t + θ * h) - F t) := by
  have hi0 : Integrable (fun θ => F (h * θ + t)) volume :=
    (hFi.comp_add_right t).comp_mul_left' hh
  have hi : IntervalIntegrable (fun θ => F (t + θ * h)) volume 0 1 := by
    have e : (fun θ => F (t + θ * h)) = fun θ => F (h * θ + t) := by
      funext θ; congr 1; ring
    rw [e]; exact hi0.intervalIntegrable
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const]
  have e : ∫ θ in (0:ℝ)..1, F (t + θ * h) = h⁻¹ • ∫ r in t..t + h, F r := by
    have := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) F hh t
    simp only [mul_zero, zero_add, mul_one] at this
    rw [add_comm h t] at this
    rw [← this]
    congr 1; funext θ; congr 1; ring
  rw [e, intervalIntegral.integral_const, sub_zero, one_smul]
  rfl

lemma avg_eLpNorm_le {g : ℝ → ℝ → E} (hg : StronglyMeasurable (Function.uncurry g))
    {M : ℝ≥0∞} (hb : ∀ θ ∈ Ioc (0:ℝ) 1, eLpNorm (g θ) 2 volume ≤ M) :
    eLpNorm (fun t => ∫ θ in Ioc (0:ℝ) 1, g θ t) 2 volume ≤ M := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  have hpt : ∀ t, ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ) ≤
      ∫⁻ θ in Ioc (0:ℝ) 1, ‖g θ t‖ₑ ^ (2:ℝ) := by
    intro t
    have hm : AEStronglyMeasurable (fun θ => g θ t) (volume.restrict (Ioc (0:ℝ) 1)) :=
      (hg.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc (0:ℝ) 1))
      (fun θ => g θ t)
    have h2 := eLpNorm_le_eLpNorm_of_exponent_le (μ := volume.restrict (Ioc (0:ℝ) 1))
      (p := 1) (q := 2) (by norm_num) hm
    rw [eLpNorm_one_eq_lintegral_enorm,
      eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at h2
    simp only [ENNReal.toReal_ofNat] at h2
    calc ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ)
        ≤ ((∫⁻ θ in Ioc (0:ℝ) 1, ‖g θ t‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))) ^ (2:ℝ) := by
          gcongr; exact h1.trans h2
      _ = _ := by rw [← ENNReal.rpow_mul]; norm_num
  have hmeas : AEMeasurable (Function.uncurry fun (t θ : ℝ) => ‖g θ t‖ₑ ^ (2:ℝ))
      (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) :=
    ((hg.comp_measurable measurable_swap).enorm.pow_const (2:ℝ)).aemeasurable
  have hsw := lintegral_lintegral_swap hmeas
  have hθ : ∀ θ ∈ Ioc (0:ℝ) 1, ∫⁻ t, ‖g θ t‖ₑ ^ (2:ℝ) ≤ M ^ (2:ℝ) := by
    intro θ hθ
    have := hb θ hθ
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at this
    simp only [ENNReal.toReal_ofNat] at this
    calc ∫⁻ t, ‖g θ t‖ₑ ^ (2:ℝ) = ((∫⁻ t, ‖g θ t‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))) ^ (2:ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ M ^ (2:ℝ) := by gcongr
  have htot : ∫⁻ t, ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ) ≤ M ^ (2:ℝ) := by
    calc ∫⁻ t, ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ)
        ≤ ∫⁻ t, ∫⁻ θ in Ioc (0:ℝ) 1, ‖g θ t‖ₑ ^ (2:ℝ) := lintegral_mono fun t => hpt t
      _ = ∫⁻ θ in Ioc (0:ℝ) 1, ∫⁻ t, ‖g θ t‖ₑ ^ (2:ℝ) := hsw
      _ ≤ ∫⁻ θ in Ioc (0:ℝ) 1, M ^ (2:ℝ) := setLIntegral_mono' measurableSet_Ioc hθ
      _ = M ^ (2:ℝ) := by simp
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ t, ‖∫ θ in Ioc (0:ℝ) 1, g θ t‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))
      ≤ (M ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by gcongr
    _ = M := by rw [← ENNReal.rpow_mul]; norm_num

/-- Steklov averages converge in `L²(ℝ; E)`. -/
theorem stek_tendsto {F : ℝ → E} (hF : MemLp F 2 volume) (hFm : StronglyMeasurable F)
    (hFi : Integrable F volume) :
    Tendsto (fun h => eLpNorm (fun t => stek F h t - F t) 2 volume) (𝓝[≠] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  have hts := trans_small hF hε'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hts
  have hev1 : ∀ᶠ h in 𝓝[≠] (0:ℝ), h ∈ Metric.ball (0:ℝ) δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)
  have hev2 : ∀ᶠ h in 𝓝[≠] (0:ℝ), h ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hev1, hev2] with h hb hh0
  have e : (fun t => stek F h t - F t) = fun t => ∫ θ in Ioc (0:ℝ) 1, (F (t + θ * h) - F t) := by
    funext t; rw [stek_sub hFi hh0 t, intervalIntegral.integral_of_le zero_le_one]
  rw [e]
  refine (avg_eLpNorm_le (g := fun θ t => F (t + θ * h) - F t) ?_ ?_).trans
    (ENNReal.ofReal_toReal hεt).le
  · exact ((hFm.comp_measurable (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 + p.1 * h)).sub
      (hFm.comp_measurable measurable_snd) :)
  · intro θ hθ
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right] at hb
    rw [dist_zero_right, norm_mul]
    calc ‖θ‖ * ‖h‖ ≤ 1 * ‖h‖ := by
          gcongr; rw [Real.norm_eq_abs, abs_of_pos hθ.1]; exact hθ.2
      _ < δ := by simpa using hb


lemma stek_isPrim {F : ℝ → E} (hFi : Integrable F volume) (h a b : ℝ) :
    IsPrim (stek F h) (fun r => h⁻¹ • (F (r + h) - F r)) a b := by
  have hsh : Integrable (fun r => F (r + h)) volume := hFi.comp_add_right h
  refine ⟨((hsh.sub hFi).smul h⁻¹).integrableOn, fun s _ t _ => ?_⟩
  have hI : ∀ x y : ℝ, IntervalIntegrable F volume x y := fun x y => hFi.intervalIntegrable
  have hI2 : ∀ x y : ℝ, IntervalIntegrable (fun r => F (r + h)) volume x y :=
    fun x y => hsh.intervalIntegrable
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub (hI2 _ _) (hI _ _),
    intervalIntegral.integral_comp_add_right F h]
  simp only [stek]
  rw [← smul_sub]
  congr 1
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hI t s) (hI s (s + h))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hI t (s + h)) (hI (s + h) (t + h))
  have e3 := intervalIntegral.integral_symm (μ := volume) (f := F) s t
  rw [← e2, ← e1, e3]
  abel

end S

lemma ae_shift {P : ℝ → Prop} (hP : ∀ᵐ s, P s) (h : ℝ) : ∀ᵐ s, P (s + h) :=
  (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hP

section unif
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma stek_unif {Φ : ℝ → E} {T : ℝ} (hΦ : ContinuousOn Φ (Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → ∀ t, uIcc t (t + h) ⊆ Icc 0 T →
      ‖stek Φ h t - Φ t‖ ≤ ε := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hΦ
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
  refine ⟨δ, hδ, fun h hh hhδ t hsub => ?_⟩
  have htI : t ∈ Icc 0 T := hsub left_mem_uIcc
  have hint : IntervalIntegrable Φ volume t (t + h) :=
    (hΦ.mono hsub).intervalIntegrable
  have e : stek Φ h t - Φ t = h⁻¹ • ∫ r in t..t + h, (Φ r - Φ t) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
      smul_sub, stek]
    congr 1
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs]
  have hb : ‖∫ r in t..t + h, (Φ r - Φ t)‖ ≤ ε * |t + h - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hrI : r ∈ uIcc t (t + h) := uIoc_subset_uIcc hr
    rw [← dist_eq_norm]
    refine (hδ' r (hsub hrI) t htI ?_).le
    rw [Real.dist_eq]
    calc |r - t| ≤ |t + h - t| := abs_sub_left_of_mem_uIcc hrI
      _ = |h| := by rw [add_sub_cancel_left]
      _ < δ := hhδ
  rw [add_sub_cancel_left] at hb
  have hpos : 0 < |h| := abs_pos.2 hh
  calc |h|⁻¹ * ‖∫ r in t..t + h, (Φ r - Φ t)‖ ≤ |h|⁻¹ * (ε * |h|) := by gcongr
    _ = ε := by field_simp

end unif

/-- `(∫ₐᵇ g)² ≤ (b - a) ∫ₐᵇ g²`. -/
lemma sq_intervalIntegral_le' {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hg2 : IntervalIntegrable (fun s => g s ^ 2) volume a b) :
    (∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, g s ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  set m := (∫ s in a..b, g s) / (b - a)
  have h0 : 0 ≤ ∫ s in a..b, (g s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg _)
  have e : ∫ s in a..b, (g s - m) ^ 2 =
      (∫ s in a..b, g s ^ 2) - 2 * m * (∫ s in a..b, g s) + (b - a) * m ^ 2 := by
    have : ∀ s, (g s - m) ^ 2 = g s ^ 2 - 2 * m * g s + m ^ 2 := fun s => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
  rw [e] at h0
  have hba : 0 < b - a := by linarith
  have hm : m * (b - a) = ∫ s in a..b, g s := by simp only [m]; field_simp
  rw [← hm] at h0 ⊢
  nlinarith [h0]

end HypW

-- ===== ECCore =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

section primops
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

lemma IsPrim.add {f f' g g' : ℝ → X} {a b : ℝ} (hf : IsPrim f f' a b) (hg : IsPrim g g' a b) :
    IsPrim (fun t => f t + g t) (fun t => f' t + g' t) a b := by
  refine ⟨hf.1.add hg.1, fun s hs t ht => ?_⟩
  rw [intervalIntegral.integral_add (hf.intervalIntegrable hs ht) (hg.intervalIntegrable hs ht),
    ← hf.2 s hs t ht, ← hg.2 s hs t ht, add_sub_add_comm]

lemma IsPrim.sub {f f' g g' : ℝ → X} {a b : ℝ} (hf : IsPrim f f' a b) (hg : IsPrim g g' a b) :
    IsPrim (fun t => f t - g t) (fun t => f' t - g' t) a b := by
  refine ⟨hf.1.sub hg.1, fun s hs t ht => ?_⟩
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable hs ht) (hg.intervalIntegrable hs ht),
    ← hf.2 s hs t ht, ← hg.2 s hs t ht, sub_sub_sub_comm]

lemma IsPrim.const_smul {f f' : ℝ → X} {a b : ℝ} (hf : IsPrim f f' a b) (c : ℝ) :
    IsPrim (fun t => c • f t) (fun t => c • f' t) a b := by
  refine ⟨hf.1.smul c, fun s hs t ht => ?_⟩
  rw [intervalIntegral.integral_smul, ← hf.2 s hs t ht, smul_sub]

lemma IsPrim.congr_deriv {f f' g' : ℝ → X} {a b : ℝ} (hf : IsPrim f f' a b)
    (h : ∀ᵐ r ∂(volume.restrict (Icc a b)), f' r = g' r) : IsPrim f g' a b := by
  refine ⟨hf.1.congr h, fun s hs t ht => ?_⟩
  rw [hf.2 s hs t ht]
  refine intervalIntegral.integral_congr_ae ?_
  have h' : ∀ᵐ r, r ∈ Icc a b → f' r = g' r := (ae_restrict_iff' measurableSet_Icc).1 h
  filter_upwards [h'] with r hr hrI
  refine hr ?_
  have := uIoc_subset_uIcc hrI
  rcases le_total s t with hst | hst
  · rw [uIcc_of_le hst] at this; exact ⟨hs.1.trans this.1, this.2.trans ht.2⟩
  · rw [uIcc_of_ge hst] at this; exact ⟨ht.1.trans this.1, this.2.trans hs.2⟩

end primops

section energy
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The embedding `ℋ → 𝒱'`. -/
noncomputable def jE (ι : V →L[ℝ] H) : H →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip ι).comp (innerSL ℝ)

lemma jE_apply (ι : V →L[ℝ] H) (h : H) (v : V) : jE ι h v = inner ℝ h (ι v) := rfl

/-- The energy formula for a smoothed approximate solution. -/
theorem energy_formula (ι : V →L[ℝ] H) {T M : ℝ} (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T)
    {P p : ℝ → V} {π q G : ℝ → H} {Y DY : ℝ → StrongDual ℝ V}
    (hP : IsPrim P p a b) (hπ : IsPrim π q a b) (hY : IsPrim Y DY a b)
    (r1 : ∀ᵐ r ∂(volume.restrict (Icc a b)), ι (p r) = π r)
    (r2 : ∀ᵐ r ∂(volume.restrict (Icc a b)), jE ι (q r) = jE ι (G r) - Y r) :
    IntervalIntegrable (fun r => 2 * inner ℝ (G r) (π r) - A' r (P r) (P r) +
        2 * (DY r (P r) - A r (p r) (P r))) volume a b ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖π t‖ ^ 2 + A t (P t) (P t) =
        (‖π s‖ ^ 2 - A s (P s) (P s) + 2 * Y s (P s)) +
        (∫ r in s..t, (2 * inner ℝ (G r) (π r) - A' r (P r) (P r) +
          2 * (DY r (P r) - A r (p r) (P r)))) +
        2 * (A t (P t) (P t) - Y t (P t)) := by
  have h1 : IsPrim (fun t => innerSL ℝ (π t) (π t))
      (fun t => innerSL ℝ (q t) (π t) + innerSL ℝ (π t) (q t)) a b :=
    IsPrim.bilin (innerSL ℝ) hab hπ hπ
  have h2 := IsPrim.form A A' hAM hA'M hmeas hftc hab hsub hP hP
  have h3 : IsPrim (fun t => ContinuousLinearMap.id ℝ (StrongDual ℝ V) (Y t) (P t))
      (fun t => ContinuousLinearMap.id ℝ (StrongDual ℝ V) (DY t) (P t) +
        ContinuousLinearMap.id ℝ (StrongDual ℝ V) (Y t) (p t)) a b :=
    IsPrim.bilin (ContinuousLinearMap.id ℝ (StrongDual ℝ V)) hab hY hP
  have hΨ := (h1.sub h2).add (h3.const_smul 2)
  simp only [ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul] at hΨ
  set g : ℝ → ℝ := fun r => 2 * inner ℝ (G r) (π r) - A' r (P r) (P r) +
        2 * (DY r (P r) - A r (p r) (P r)) with hg
  have hcongr : ∀ᵐ r ∂(volume.restrict (Icc a b)),
      (inner ℝ (q r) (π r) + inner ℝ (π r) (q r) -
        (A' r (P r) (P r) + A r (p r) (P r) + A r (P r) (p r)) +
          2 * (DY r (P r) + Y r (p r))) = g r := by
    filter_upwards [r1, r2, ae_restrict_mem measurableSet_Icc] with r e1 e2 hr
    have hrT := hsub hr
    have e3 : inner ℝ (q r) (π r) = inner ℝ (G r) (π r) - Y r (p r) := by
      have := congrArg (fun L => L (p r)) e2
      simp only [jE_apply, sub_apply] at this
      rw [e1] at this
      exact this
    have e4 : A r (P r) (p r) = A r (p r) (P r) := hsymm r hrT _ _
    rw [real_inner_comm (q r) (π r), e3, e4, hg]
    ring
  have hΨ' := hΨ.congr_deriv hcongr
  refine ⟨hΨ'.intervalIntegrable ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩, fun s hs t ht => ?_⟩
  have := hΨ'.2 s hs t ht
  rw [← this]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- Standing hypotheses on the time-dependent form. -/
structure FormHyp (T M : ℝ) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) : Prop where
  hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖
  hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖
  hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x
  hmeas : ∀ x y, Measurable (fun t => A' t x y)
  hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y

variable {T M : ℝ} {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ}

lemma FormHyp.opNorm_le (hF : FormHyp T M A A') {t : ℝ} (ht : t ∈ Icc 0 T) (x : V) :
    ‖A t x‖ ≤ |M| * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
    rw [Real.norm_eq_abs]
    exact (hF.hAM t ht x y).trans (by gcongr; exact le_abs_self M)

lemma FormHyp.diff_opNorm_le (hF : FormHyp T M A A') {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (x : V) : ‖A t x - A s x‖ ≤ |M| * |t - s| * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
    rw [Real.norm_eq_abs, sub_apply]
    exact (form_lip A A' hF.hA'M hF.hftc hs ht x y).trans (by gcongr; exact le_abs_self M)

lemma FormHyp.clampF_cont (hF : FormHyp T M A A') (hT : 0 ≤ T) : Continuous (clampF A hT) := by
  have hL : LipschitzWith (Real.toNNReal |M|) (clampF A hT) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg M)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [sub_apply]
    have h1 := hF.diff_opNorm_le (projIcc 0 T hT t).2 (projIcc 0 T hT s).2 x
    simp only [clampF]
    refine h1.trans ?_
    have h2 : |((projIcc 0 T hT s : ℝ)) - (projIcc 0 T hT t : ℝ)| ≤ dist s t := by
      rw [← Real.dist_eq]
      have := (LipschitzWith.projIcc (a := (0:ℝ)) (b := T) hT).dist_le_mul s t
      simpa [Subtype.dist_eq] using this
    rw [abs_sub_comm] at h2
    calc |M| * |((projIcc 0 T hT s : ℝ)) - (projIcc 0 T hT t : ℝ)| * ‖x‖
        ≤ |M| * dist s t * ‖x‖ := by
          gcongr
          rwa [abs_sub_comm]
      _ = |M| * dist s t * ‖x‖ := rfl
  exact hL.continuous

/-- `Λ t = A t (U t)` on `[0, T]`, `0` outside. -/
noncomputable def Lam (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (T : ℝ) (U : ℝ → V) : ℝ → StrongDual ℝ V :=
  fun t => (Icc 0 T).indicator (fun t => A t (U t)) t

lemma Lam_of_mem {U : ℝ → V} {t : ℝ} (ht : t ∈ Icc 0 T) : Lam A T U t = A t (U t) := by
  simp [Lam, ht]

lemma Lam_integrable (hF : FormHyp T M A A') (hT : 0 ≤ T) {U : ℝ → V} (hU : Integrable U volume) :
    Integrable (Lam A T U) volume := by
  have hg : Continuous (fun q : ℝ × V => clampF A hT q.1 q.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := StrongDual ℝ V)).continuous.comp
      (((hF.clampF_cont hT).comp continuous_fst).prodMk continuous_snd)
  have hm : AEStronglyMeasurable (fun t => clampF A hT t (U t)) volume :=
    hg.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hU.1)
  have hm2 : AEStronglyMeasurable (Lam A T U) volume := by
    have : Lam A T U = (Icc 0 T).indicator (fun t => clampF A hT t (U t)) := by
      funext t
      by_cases ht : t ∈ Icc 0 T
      · simp [Lam, ht, clampF_eq A hT ht]
      · simp [Lam, ht]
    rw [this]; exact hm.indicator measurableSet_Icc
  refine (hU.norm.const_mul |M|).mono' hm2 (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc 0 T
  · rw [Lam_of_mem ht]; exact hF.opNorm_le ht _
  · simp [Lam, ht]; positivity

/-- The remainder `K = DY - A(p)` of the Steklov tuple. -/
lemma stek_K_eq {U : ℝ → V} {h r : ℝ} (hr : r ∈ Icc 0 T) (hrh : r + h ∈ Icc 0 T) (y : V) :
    (h⁻¹ • (Lam A T U (r + h) - Lam A T U r) - A r (h⁻¹ • (U (r + h) - U r))) y =
      h⁻¹ * (A (r + h) (U (r + h)) y - A r (U (r + h)) y) := by
  rw [Lam_of_mem hr, Lam_of_mem hrh]
  simp only [sub_apply, smul_apply, map_smul, map_sub, smul_eq_mul]
  ring

lemma stek_K_bound (hF : FormHyp T M A A') {U : ℝ → V} {h r : ℝ} (hh : h ≠ 0)
    (hr : r ∈ Icc 0 T) (hrh : r + h ∈ Icc 0 T) (y : V) :
    |(h⁻¹ • (Lam A T U (r + h) - Lam A T U r) - A r (h⁻¹ • (U (r + h) - U r))) y| ≤
      |M| * ‖U (r + h)‖ * ‖y‖ := by
  rw [stek_K_eq hr hrh, abs_mul, abs_inv]
  have := form_lip A A' hF.hA'M hF.hftc hr hrh (U (r + h)) y
  rw [add_sub_cancel_left] at this
  have hpos : 0 < |h| := abs_pos.2 hh
  rw [inv_mul_le_iff₀ hpos]
  calc |A (r + h) (U (r + h)) y - A r (U (r + h)) y| ≤ M * |h| * ‖U (r + h)‖ * ‖y‖ := this
    _ ≤ |M| * |h| * ‖U (r + h)‖ * ‖y‖ := by gcongr; exact le_abs_self M
    _ = |h| * (|M| * ‖U (r + h)‖ * ‖y‖) := by ring

/-- The commutator `C = A(P) - Y` of the Steklov tuple is small. -/
lemma stek_C_bound (hF : FormHyp T M A A') {U : ℝ → V} (hU : Integrable U volume) {h t : ℝ}
    (hh : h ≠ 0) (hsub : uIcc t (t + h) ⊆ Icc 0 T) (y : V) :
    |(A t (stek U h t) - stek (Lam A T U) h t) y| ≤
      |M| * ‖y‖ * ∫ r in Ι t (t + h), ‖U r‖ := by
  have hT : 0 ≤ T := (hsub left_mem_uIcc).1.trans (hsub left_mem_uIcc).2
  have htI : t ∈ Icc 0 T := hsub left_mem_uIcc
  have hUi : IntervalIntegrable U volume t (t + h) := hU.intervalIntegrable
  have hLi : IntervalIntegrable (Lam A T U) volume t (t + h) :=
    (Lam_integrable hF hT hU).intervalIntegrable
  have e1 : A t (stek U h t) y = h⁻¹ * ∫ r in t..t + h, A t (U r) y := by
    simp only [stek, map_smul, smul_apply, smul_eq_mul]
    congr 1
    rw [← (A t).intervalIntegral_comp_comm hUi]
    rw [ContinuousLinearMap.intervalIntegral_apply (((A t).integrable_comp hU).intervalIntegrable)]
  have e2 : stek (Lam A T U) h t y = h⁻¹ * ∫ r in t..t + h, Lam A T U r y := by
    simp only [stek, smul_apply, smul_eq_mul]
    congr 1
    exact ContinuousLinearMap.intervalIntegral_apply hLi y
  have hi1 : IntervalIntegrable (fun r => A t (U r) y) volume t (t + h) :=
    (((ContinuousLinearMap.apply ℝ ℝ y).comp (A t)).integrable_comp hU).intervalIntegrable
  have hi2 : IntervalIntegrable (fun r => Lam A T U r y) volume t (t + h) :=
    ((ContinuousLinearMap.apply ℝ ℝ y).integrable_comp (Lam_integrable hF hT hU)).intervalIntegrable
  rw [sub_apply, e1, e2, ← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, abs_mul, abs_inv]
  have hpos : 0 < |h| := abs_pos.2 hh
  rw [inv_mul_le_iff₀ hpos]
  have hb : ∀ r ∈ Ι t (t + h), ‖A t (U r) y - Lam A T U r y‖ ≤ |M| * |h| * ‖y‖ * ‖U r‖ := by
    intro r hr
    have hrI : r ∈ Icc 0 T := hsub (uIoc_subset_uIcc hr)
    rw [Lam_of_mem hrI, Real.norm_eq_abs]
    have := form_lip A A' hF.hA'M hF.hftc hrI htI (U r) y
    refine this.trans ?_
    have hrt : |t - r| ≤ |h| := by
      have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hr)
      rw [add_sub_cancel_left] at this; rwa [abs_sub_comm] at this
    calc M * |t - r| * ‖U r‖ * ‖y‖ ≤ |M| * |h| * ‖U r‖ * ‖y‖ := by
          gcongr; exact le_abs_self M
      _ = |M| * |h| * ‖y‖ * ‖U r‖ := by ring
  calc |∫ r in t..t + h, (A t (U r) y - Lam A T U r y)|
      = ‖∫ r in t..t + h, (A t (U r) y - Lam A T U r y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ r in Ι t (t + h), ‖A t (U r) y - Lam A T U r y‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r in Ι t (t + h), |M| * |h| * ‖y‖ * ‖U r‖ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc hb
        · exact (hi1.sub hi2).def'.norm
        · exact (hU.norm.const_mul _).integrableOn
    _ = |h| * (|M| * ‖y‖ * ∫ r in Ι t (t + h), ‖U r‖) := by
        rw [integral_const_mul]; ring

end energy

end HypW

-- ===== ECBase =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace HypW

open HunterPDE.Hyperbolic

section vdbr
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem vec_dbr (ℓ : ℕ → StrongDual ℝ X) (hsep : ∀ x, (∀ k, ℓ k x = 0) → x = 0)
    {T : ℝ} (hT : 0 < T) {Φ ψ : ℝ → X} (hd : HasWeakTimeDeriv T Φ ψ)
    (hΦ : IntegrableOn Φ (Ioo 0 T)) (hψ : IntegrableOn ψ (Ioo 0 T)) :
    ∃ c : X, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Φ t = c + ∫ s in (0:ℝ)..t, ψ s := by
  have hψI : IntegrableOn ψ (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hψ)
  have hPc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, ψ s) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := ψ) (a := 0) (b := T)
      (by rw [uIcc_of_le hT.le]; exact hψI)
    rwa [uIcc_of_le hT.le] at this
  have hPi : IntegrableOn (fun t => ∫ s in (0:ℝ)..t, ψ s) (Ioo 0 T) :=
    hPc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set R : ℝ → X := fun t => Φ t - ∫ s in (0:ℝ)..t, ψ s with hR
  have hRi : IntegrableOn R (Ioo 0 T) := hΦ.sub hPi
  set c : X := T⁻¹ • ∫ t in Ioo 0 T, R t with hc
  refine ⟨c, ?_⟩
  have hk : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ℓ k (R t) = ℓ k c := by
    intro k
    obtain ⟨C, hC⟩ := dbr_scalar hT ((ℓ k).integrable_comp hΦ) ((ℓ k).integrable_comp hψ)
      (hwd_scalar hd (ℓ k))
    have hPk : ∀ t ∈ Icc 0 T, ℓ k (∫ s in (0:ℝ)..t, ψ s) = ∫ s in (0:ℝ)..t, ℓ k (ψ s) := by
      intro t ht
      refine ((ℓ k).intervalIntegral_comp_comm ?_).symm
      exact (hψI.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    have hRk : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ℓ k (R t) = C := by
      filter_upwards [hC, ae_restrict_mem measurableSet_Ioo] with t h1 h2
      simp only [hR, map_sub]
      rw [hPk t (Ioo_subset_Icc_self h2), h1]; ring
    have hck : ℓ k c = C := by
      simp only [hc, map_smul, smul_eq_mul]
      rw [← (ℓ k).integral_comp_comm hRi, integral_congr_ae hRk]
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
        Real.volume_real_Ioo, sub_zero, smul_eq_mul]
      rw [max_eq_left hT.le]
      field_simp
    filter_upwards [hRk] with t ht
    rw [ht, hck]
  have hall : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ k, ℓ k (R t) = ℓ k c := ae_all_iff.2 hk
  filter_upwards [hall] with t ht
  have : R t - c = 0 := hsep _ fun k => by rw [map_sub, ht k, sub_self]
  rw [sub_eq_zero] at this
  simp only [hR] at this
  rw [← this]; abel

end vdbr

lemma sep_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] :
    ∃ ℓ : ℕ → StrongDual ℝ H, ∀ x, (∀ k, ℓ k x = 0) → x = 0 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  refine ⟨fun k => innerSL ℝ (d k), fun x hx => ?_⟩
  have h1 : ∀ y, inner ℝ y x = 0 := by
    intro y
    refine hd.induction_on (p := fun y => inner ℝ y x = 0) y ?_ (fun k => by simpa using hx k)
    exact isClosed_eq ((innerSL ℝ x).continuous.congr fun y => real_inner_comm _ _) continuous_const
  exact inner_self_eq_zero.1 (h1 x)

lemma sep_dual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace.SeparableSpace V] :
    ∃ ℓ : ℕ → StrongDual ℝ (StrongDual ℝ V), ∀ x, (∀ k, ℓ k x = 0) → x = 0 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V
  refine ⟨fun k => ContinuousLinearMap.apply ℝ ℝ (d k), fun φ hφ => ?_⟩
  ext v
  refine hd.induction_on (p := fun v => φ v = (0 : StrongDual ℝ V) v) v ?_ (fun k => by simpa using hφ k)
  exact isClosed_eq φ.continuous continuous_const


end HypW

-- ===== Volt =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

section picard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extension of a function on `[0, T]` to `ℝ` by clamping. -/
noncomputable def clampExt {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (0:ℝ) T, E)) : ℝ → E :=
  fun s => v (projIcc 0 T hT s)

lemma clampExt_cont {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (0:ℝ) T, E)) : Continuous (clampExt hT v) :=
  v.continuous.comp continuous_projIcc

lemma clampExt_mem {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (0:ℝ) T, E)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    clampExt hT v s = v ⟨s, hs⟩ := by
  simp [clampExt, projIcc_of_mem hT hs]

variable {T K : ℝ} (A : ℝ → E →L[ℝ] E) (F : ℝ → E)

lemma volterra_integrand_int
    (hAm : ∀ v : ℝ → E, Continuous v → AEStronglyMeasurable (fun s => A s (v s)) (volume.restrict (Ioc 0 T)))
    (hAb : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ‖A s‖ ≤ K)
    (hF : IntegrableOn F (Ioc 0 T)) (v : ℝ → E) (hv : Continuous v) :
    IntegrableOn (fun s => A s (v s) + F s) (Ioc 0 T) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hv.continuousOn
  have h1 : Integrable (fun s => A s (v s)) (volume.restrict (Ioc 0 T)) := by
    refine Integrable.mono' (integrable_const (K * B)) (hAm v hv) ?_
    filter_upwards [hAb, ae_restrict_mem measurableSet_Ioc] with s hs hsI
    calc ‖A s (v s)‖ ≤ ‖A s‖ * ‖v s‖ := (A s).le_opNorm _
      _ ≤ K * B := mul_le_mul hs (hB s ⟨hsI.1.le, hsI.2⟩) (norm_nonneg _)
          ((norm_nonneg _).trans hs)
  exact h1.add hF

lemma intervalInt_of_Ioc {g : ℝ → E} (hT : 0 < T) (hg : IntegrableOn g (Ioc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : IntervalIntegrable g volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hg.mono_set (Ioc_subset_Ioc_right ht.2))

lemma volterra_step_bound (hT : 0 < T)
    (hAm : ∀ v : ℝ → E, Continuous v → AEStronglyMeasurable (fun s => A s (v s)) (volume.restrict (Ioc 0 T)))
    (hAb : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ‖A s‖ ≤ K)
    (hF : IntegrableOn F (Ioc 0 T)) (u₁ u₂ : ℝ → E) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (b : ℝ → ℝ) (hb : Continuous b)
    (hub : ∀ s ∈ Icc 0 T, ‖u₁ s - u₂ s‖ ≤ b s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(∫ s in (0:ℝ)..t, (A s (u₁ s) + F s)) - ∫ s in (0:ℝ)..t, (A s (u₂ s) + F s)‖ ≤
      K * ∫ s in (0:ℝ)..t, b s := by
  have i1 := intervalInt_of_Ioc hT (volterra_integrand_int A F hAm hAb hF u₁ hu₁) ht
  have i2 := intervalInt_of_Ioc hT (volterra_integrand_int A F hAm hAb hF u₂ hu₂) ht
  rw [← intervalIntegral.integral_sub i1 i2]
  have hae := (ae_restrict_iff' measurableSet_Ioc).1 hAb
  have hbI : IntervalIntegrable b volume 0 t := hb.intervalIntegrable _ _
  have hKb : K * ∫ s in (0:ℝ)..t, b s = ∫ s in (0:ℝ)..t, K * b s :=
    (intervalIntegral.integral_const_mul K b).symm
  rw [hKb]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ (hbI.const_mul K)
  filter_upwards [hae] with s hs hsI
  have hsT : s ∈ Icc 0 T := ⟨hsI.1.le, hsI.2.trans ht.2⟩
  have hK0 : s ∈ Ioc 0 T := ⟨hsI.1, hsI.2.trans ht.2⟩
  have : A s (u₁ s) + F s - (A s (u₂ s) + F s) = A s (u₁ s - u₂ s) := by
    rw [map_sub]; abel
  rw [this]
  calc ‖A s (u₁ s - u₂ s)‖ ≤ ‖A s‖ * ‖u₁ s - u₂ s‖ := (A s).le_opNorm _
    _ ≤ K * b s := mul_le_mul (hs hK0) (hub s hsT) (norm_nonneg _)
        ((norm_nonneg _).trans (hs hK0))

open scoped Nat in
lemma int_bound_poly (K D t : ℝ) (m : ℕ) :
    K * ∫ s in (0:ℝ)..t, (K * s) ^ m / (m ! : ℝ) * D = (K * t) ^ (m + 1) / ((m + 1)! : ℝ) * D := by
  have : ∀ s : ℝ, (K * s) ^ m / (m ! : ℝ) * D = (K ^ m / (m ! : ℝ) * D) * s ^ m := by
    intro s; rw [mul_pow]; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
  push_cast
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (m ! : ℝ) ≠ 0 := by positivity
  simp only [zero_pow (Nat.succ_ne_zero m), sub_zero]
  rw [mul_pow, pow_succ K m, pow_succ]
  field_simp

open scoped Nat in
theorem volterra_exists (hT : 0 < T) (hK : 0 ≤ K)
    (hAm : ∀ v : ℝ → E, Continuous v → AEStronglyMeasurable (fun s => A s (v s)) (volume.restrict (Ioc 0 T)))
    (hAb : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ‖A s‖ ≤ K)
    (hF : IntegrableOn F (Ioc 0 T)) (c0 : E) :
    ∃ c : ℝ → E, Continuous c ∧ ∀ t ∈ Icc 0 T, c t = c0 + ∫ s in (0:ℝ)..t, (A s (c s) + F s) := by
  have hex : ∀ v : C(Icc (0:ℝ) T, E), ∃ w : C(Icc (0:ℝ) T, E), ∀ t : Icc (0:ℝ) T,
      w t = c0 + ∫ s in (0:ℝ)..t, (A s (clampExt hT.le v s) + F s) := by
    intro v
    have hint := volterra_integrand_int A F hAm hAb hF _ (clampExt_cont hT.le v)
    have hI : IntegrableOn (fun s => A s (clampExt hT.le v s) + F s) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact (integrableOn_Icc_iff_integrableOn_Ioc).2 hint
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) hI
    rw [uIcc_of_le hT.le] at hc
    refine ⟨⟨fun t => c0 + ∫ s in (0:ℝ)..t, (A s (clampExt hT.le v s) + F s), ?_⟩, fun t => rfl⟩
    exact continuous_const.add (hc.comp_continuous continuous_subtype_val (fun t => t.2))
  choose Φ hΦ using hex
  -- iterate bound
  have hiter : ∀ (m : ℕ) (v w : C(Icc (0:ℝ) T, E)) (t : Icc (0:ℝ) T),
      ‖(Φ^[m] v) t - (Φ^[m] w) t‖ ≤ (K * t) ^ m / (m ! : ℝ) * dist v w := by
    intro m
    induction m with
    | zero =>
      intro v w t
      simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_mul]
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist t
    | succ m ih =>
      intro v w t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hΦ, hΦ, add_sub_add_left_eq_sub]
      have hb := volterra_step_bound A F hT hAm hAb hF
        (clampExt hT.le (Φ^[m] v)) (clampExt hT.le (Φ^[m] w)) (clampExt_cont hT.le _)
        (clampExt_cont hT.le _) (fun s => (K * s) ^ m / (m ! : ℝ) * dist v w)
        (by fun_prop) (t := (t : ℝ)) (fun s hs => by
          rw [clampExt_mem hT.le _ hs, clampExt_mem hT.le _ hs]
          exact ih v w ⟨s, hs⟩) t.2
      rw [int_bound_poly K (dist v w) t m] at hb
      exact hb
  have hlip : ∀ m : ℕ, LipschitzWith (((K * T) ^ m / (m ! : ℝ)).toNNReal) (Φ^[m]) := by
    intro m
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    have hc0 : (0:ℝ) ≤ (K * T) ^ m / (m ! : ℝ) := by positivity
    rw [Real.coe_toNNReal _ hc0, mul_comm]
    rw [ContinuousMap.dist_le (by have : 0 ≤ dist v w := dist_nonneg; positivity)]
    intro t
    rw [dist_eq_norm]
    refine (hiter m v w t).trans ?_
    have : (K * (t : ℝ)) ^ m ≤ (K * T) ^ m :=
      pow_le_pow_left₀ (mul_nonneg hK t.2.1) (mul_le_mul_of_nonneg_left t.2.2 hK) m
    have h2 : (K * (t : ℝ)) ^ m / (m ! : ℝ) ≤ (K * T) ^ m / (m ! : ℝ) :=
      div_le_div_of_nonneg_right this (by positivity)
    exact (mul_le_mul_of_nonneg_right h2 (dist_nonneg : (0:ℝ) ≤ dist v w)).trans_eq (mul_comm _ _)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (K * T) ^ m / (m ! : ℝ) < 1 := by
    have := FloorSemiring.tendsto_pow_div_factorial_atTop (K * T)
    exact (this.eventually (gt_mem_nhds one_pos)).exists
  have hcontr : ContractingWith (((K * T) ^ m / (m ! : ℝ)).toNNReal) (Φ^[m]) := by
    refine ⟨?_, hlip m⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
    simpa using hm
  have hfix := hcontr.isFixedPt_fixedPoint_iterate
  set v := hcontr.fixedPoint (Φ^[m]) with hv
  refine ⟨clampExt hT.le v, clampExt_cont hT.le v, fun t ht => ?_⟩
  rw [clampExt_mem hT.le v ht]
  have h : (Φ v) ⟨t, ht⟩ = v ⟨t, ht⟩ := by rw [hfix]
  rw [hΦ] at h
  exact h.symm

end picard

end HypW

-- ===== GalA =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

section gal
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Galerkin spaces spanned by the first `N` vectors of a sequence. -/
noncomputable def gsp (d : ℕ → V) (N : ℕ) : Submodule ℝ V := Submodule.span ℝ (d '' Iio N)

instance gsp_fd (d : ℕ → V) (N : ℕ) : FiniteDimensional ℝ (gsp d N) :=
  FiniteDimensional.span_of_finite ℝ ((finite_Iio N).image d)

lemma gsp_mono (d : ℕ → V) : Monotone (gsp d) := fun _ _ h =>
  Submodule.span_mono (image_mono (Iio_subset_Iio h))

lemma d_mem_gsp (d : ℕ → V) {k N : ℕ} (h : k < N) : d k ∈ gsp d N :=
  Submodule.subset_span ⟨k, h, rfl⟩

lemma gsp_dense (d : ℕ → V) (hd : DenseRange d) : ⊤ ≤ (⨆ N, gsp d N).topologicalClosure := by
  intro x _
  have hsub : range d ⊆ ((⨆ N, gsp d N).topologicalClosure : Set V) := by
    rintro _ ⟨k, rfl⟩
    exact (⨆ N, gsp d N).le_topologicalClosure
      ((le_iSup (gsp d) (k + 1)) (d_mem_gsp d (Nat.lt_succ_self k)))
  have := closure_minimal hsub (Submodule.isClosed_topologicalClosure _)
  exact this (hd.closure_eq ▸ mem_univ x)

/-- The images in `ℋ`. -/
noncomputable def hsp (ι : V →L[ℝ] H) (d : ℕ → V) (N : ℕ) : Submodule ℝ H := (gsp d N).map (ι : V →ₗ[ℝ] H)

instance hsp_fd (ι : V →L[ℝ] H) (d : ℕ → V) (N : ℕ) : FiniteDimensional ℝ (hsp ι d N) := by
  unfold hsp; infer_instance

lemma hsp_mono (ι : V →L[ℝ] H) (d : ℕ → V) : Monotone (hsp ι d) := fun _ _ h =>
  Submodule.map_mono (gsp_mono d h)

lemma hsp_dense (ι : V →L[ℝ] H) (hι : DenseRange ι) (d : ℕ → V) (hd : DenseRange d) :
    ⊤ ≤ (⨆ N, hsp ι d N).topologicalClosure := by
  intro x _
  have hsub : range (fun k => ι (d k)) ⊆ ((⨆ N, hsp ι d N).topologicalClosure : Set H) := by
    rintro _ ⟨k, rfl⟩
    exact (⨆ N, hsp ι d N).le_topologicalClosure
      ((le_iSup (hsp ι d) (k + 1)) (Submodule.mem_map_of_mem (d_mem_gsp d (Nat.lt_succ_self k))))
  have hdd : DenseRange (fun k => ι (d k)) := hι.comp hd ι.continuous
  have := closure_minimal hsub (Submodule.isClosed_topologicalClosure _)
  exact this (hdd.closure_eq ▸ mem_univ x)

/-- An `ℋ`-orthonormal basis of a finite-dimensional subspace of `𝒱`. -/
structure GBasis (ι : V →L[ℝ] H) (E : Submodule ℝ V) where
  m : ℕ
  e : Fin m → V
  mem : ∀ k, e k ∈ E
  orth : ∀ k l, inner ℝ (ι (e k)) (ι (e l)) = if k = l then (1:ℝ) else 0
  span : ∀ x ∈ E, x = ∑ k, inner ℝ (ι (e k)) (ι x) • e k

lemma exists_gbasis (ι : V →L[ℝ] H) (hι : Function.Injective ι) (E : Submodule ℝ V)
    [FiniteDimensional ℝ E] : Nonempty (GBasis ι E) := by
  set F := E.map (ι : V →ₗ[ℝ] H)
  have : FiniteDimensional ℝ F := by infer_instance
  set b := stdOrthonormalBasis ℝ F
  have hpre : ∀ k, ∃ x ∈ E, ι x = (b k : H) := fun k => (Submodule.mem_map.1 (b k).2)
  choose e he hιe using hpre
  refine ⟨⟨_, e, he, fun k l => ?_, fun x hx => ?_⟩⟩
  · rw [hιe, hιe]
    have := b.orthonormal
    rw [orthonormal_iff_ite] at this
    simpa using this k l
  · apply hι
    have h1 := b.sum_repr' ⟨ι x, Submodule.mem_map_of_mem hx⟩
    have h2 := congrArg (fun y : F => (y : H)) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [map_sum]
    simp only [map_smul, hιe]
    refine (Eq.trans ?_ h2).symm
    refine Finset.sum_congr rfl fun k _ => ?_
    rfl

end gal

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

-- ===== GalB =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

section galN
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (ι : V →L[ℝ] H) {E : Submodule ℝ V} (gb : GBasis ι E)

/-- Projection `x ↦ ∑ (ι e_k, ι x) e_k`. -/
noncomputable def gPr : V →L[ℝ] V := ∑ k, ((innerSL ℝ (ι (gb.e k))).comp ι).smulRight (gb.e k)

lemma gPr_apply (x : V) : gPr ι gb x = ∑ k, inner ℝ (ι (gb.e k)) (ι x) • gb.e k := by
  simp [gPr]

/-- `R x = ∑ A(x, e_k) e_k`. -/
noncomputable def gR (B : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V :=
  ∑ k, (B.flip (gb.e k)).smulRight (gb.e k)

lemma gR_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (x : V) : gR ι gb B x = ∑ k, B x (gb.e k) • gb.e k := by
  simp [gR]

/-- Forcing `φ = ∑ (f, ι e_k) e_k`. -/
noncomputable def gphi (h : H) : V := ∑ k, inner ℝ h (ι (gb.e k)) • gb.e k

lemma gPr_e (j) : gPr ι gb (gb.e j) = gb.e j := by
  rw [gPr_apply]
  simp_rw [gb.orth]
  simp [Finset.sum_ite_eq']

lemma gPr_fix_sum (c : Fin gb.m → ℝ) : gPr ι gb (∑ k, c k • gb.e k) = ∑ k, c k • gb.e k := by
  simp [map_sum, map_smul, gPr_e]

lemma gR_inner (B : V →L[ℝ] V →L[ℝ] ℝ) (x v : V) :
    inner ℝ (ι (gR ι gb B x)) (ι v) = B x (gPr ι gb v) := by
  rw [gR_apply, gPr_apply, map_sum, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_left, map_smul, smul_eq_mul]
  simp [mul_comm]

lemma gphi_inner (h : H) (v : V) :
    inner ℝ (ι (gphi ι gb h)) (ι v) = inner ℝ h (ι (gPr ι gb v)) := by
  rw [gphi, gPr_apply, map_sum, sum_inner, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_left, map_smul, inner_smul_right]
  simp [real_inner_comm, mul_comm]

lemma gPr_of_mem {x : V} (hx : x ∈ E) : gPr ι gb x = x := by
  rw [gPr_apply]; exact (gb.span x hx).symm

/-- The first-order system operator `(x, y) ↦ (y, -R(t) x)`. -/
noncomputable def gB (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (t : ℝ) : V × V →L[ℝ] V × V :=
  (ContinuousLinearMap.snd ℝ V V).prod (-(gR ι gb (A t)).comp (ContinuousLinearMap.fst ℝ V V))

lemma gB_apply (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (t : ℝ) (p : V × V) :
    gB ι gb A t p = (p.2, -gR ι gb (A t) p.1) := rfl

lemma gR_norm_le {B : V →L[ℝ] V →L[ℝ] ℝ} {M : ℝ} (hB : ∀ x y, |B x y| ≤ M * ‖x‖ * ‖y‖) (x : V) :
    ‖gR ι gb B x‖ ≤ (|M| * ∑ k, ‖gb.e k‖ ^ 2) * ‖x‖ := by
  rw [gR_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |B x (gb.e k)| * ‖gb.e k‖ ≤ (|M| * ‖x‖ * ‖gb.e k‖) * ‖gb.e k‖ := by
        gcongr; exact (hB x (gb.e k)).trans (by gcongr; exact le_abs_self M)
    _ = |M| * ‖gb.e k‖ ^ 2 * ‖x‖ := by ring

end galN

section galN2
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
theorem galerkin_N (ι : V →L[ℝ] H) (T : ℝ) (hT : 0 < T) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (M θ lam : ℝ) (hθ : 0 < θ) (hM : 0 ≤ M)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (f : ℝ → H) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {E : Submodule ℝ V} (gb : GBasis ι E) (g0 h0 : V) (hg0 : g0 ∈ E) (hh0 : h0 ∈ E) :
    ∃ x y z : ℝ → V, IsPrim x y 0 T ∧ IsPrim y z 0 T ∧ x 0 = g0 ∧ y 0 = h0 ∧
      Continuous x ∧ Continuous y ∧
      (∀ t, ∀ v ∈ E, inner ℝ (ι (z t)) (ι v) + A t (x t) v = inner ℝ (f t) (ι v)) ∧
      (∀ t ∈ Icc 0 T, ‖ι (y t)‖ ^ 2 + θ * ‖x t‖ ^ 2 ≤
        (‖ι h0‖ ^ 2 + (M + 2 * |lam| * ‖ι‖ ^ 2) * ‖g0‖ ^ 2 + ∫ s in Ioo 0 T, ‖f s‖ ^ 2) *
          Real.exp ((1 + 2 * |lam| * T + M / θ) * T)) := by
  have hFH : FormHyp T M A A' := ⟨hAM, hA'M, hsymm, hmeas, hftc⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
  have hf1 : IntegrableOn f (Ioo 0 T) := hf.integrable (by norm_num)
  have hfIoc : IntegrableOn f (Ioc 0 T) := (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hf1
  set K := 1 + |M| * ∑ k, ‖gb.e k‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set G : ℝ → V × V := fun t => (0, gphi ι gb (f t)) with hG
  have hGi : IntegrableOn G (Ioc 0 T) := by
    have : IntegrableOn (fun t => gphi ι gb (f t)) (Ioc 0 T) := by
      simp only [gphi]
      refine integrable_finsetSum _ fun k _ => ?_
      exact (((innerSL ℝ (ι (gb.e k))).integrable_comp hfIoc).congr
        (Eventually.of_forall fun t => by simp [real_inner_comm])).smul_const _
    exact (integrable_zero ℝ V (volume.restrict (Ioc 0 T))).prodMk this
  have hAm : ∀ v : ℝ → V × V, Continuous v →
      AEStronglyMeasurable (fun s => gB ι gb A s (v s)) (volume.restrict (Ioc 0 T)) := by
    intro v hv
    simp only [gB_apply, gR_apply]
    refine (hv.snd.aestronglyMeasurable).prodMk ?_
    refine AEStronglyMeasurable.neg ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    refine AEStronglyMeasurable.smul_const ?_ _
    have h := aesm_cara (clampF A hT.le) (clampF_meas A A' hT.le hA'M hftc)
      (μ := volume.restrict (Ioc 0 T)) hv.fst.aestronglyMeasurable
      (aestronglyMeasurable_const (b := gb.e k))
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [clampF_eq A hT.le ⟨hs.1.le, hs.2⟩]
  have hAb : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ‖gB ι gb A s‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun p => ?_
    rw [gB_apply, Prod.norm_def, Prod.norm_def]
    have h1 := gR_norm_le ι gb (hAM s ⟨hs.1.le, hs.2⟩) p.1
    rw [norm_neg]
    refine max_le ?_ ?_
    · have h0 : 0 ≤ |M| * ∑ k, ‖gb.e k‖ ^ 2 := by positivity
      have h1K : 1 ≤ K := by rw [hK]; linarith
      calc ‖p.2‖ ≤ 1 * max ‖p.1‖ ‖p.2‖ := by rw [one_mul]; exact le_max_right _ _
        _ ≤ K * max ‖p.1‖ ‖p.2‖ := by gcongr
    · calc ‖gR ι gb (A s) p.1‖ ≤ (|M| * ∑ k, ‖gb.e k‖ ^ 2) * ‖p.1‖ := h1
        _ ≤ K * max ‖p.1‖ ‖p.2‖ := by
          gcongr
          · rw [hK]; linarith
          · exact le_max_left _ _
  obtain ⟨c, hcc, hceq⟩ := volterra_exists (gB ι gb A) G hT hK0 hAm hAb hGi (g0, h0)
  set x : ℝ → V := fun t => (c t).1 with hx
  set y : ℝ → V := fun t => (c t).2 with hy
  set z : ℝ → V := fun t => gphi ι gb (f t) - gR ι gb (A t) (x t) with hz
  have hint : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => gB ι gb A s (c s) + G s) volume 0 t :=
    fun t ht => intervalInt_of_Ioc hT (volterra_integrand_int (gB ι gb A) G hAm hAb hGi c hcc) ht
  have hxeq : ∀ t ∈ Icc 0 T, x t = g0 + ∫ s in (0:ℝ)..t, y s := by
    intro t ht
    have := congrArg Prod.fst (hceq t ht)
    simp only [Prod.fst_add] at this
    rw [hx]; simp only
    rw [this, show (∫ s in (0:ℝ)..t, (gB ι gb A s (c s) + G s)).1 =
      ∫ s in (0:ℝ)..t, (gB ι gb A s (c s) + G s).1 from
      ((ContinuousLinearMap.fst ℝ V V).intervalIntegral_comp_comm (hint t ht)).symm]
    simp [gB_apply, hG]
    rfl
  have hyeq : ∀ t ∈ Icc 0 T, y t = h0 + ∫ s in (0:ℝ)..t, z s := by
    intro t ht
    have := congrArg Prod.snd (hceq t ht)
    simp only [Prod.snd_add] at this
    rw [hy]; simp only
    rw [this, show (∫ s in (0:ℝ)..t, (gB ι gb A s (c s) + G s)).2 =
      ∫ s in (0:ℝ)..t, (gB ι gb A s (c s) + G s).2 from
      ((ContinuousLinearMap.snd ℝ V V).intervalIntegral_comp_comm (hint t ht)).symm]
    simp only [gB_apply, Prod.snd_add, hG, hz, hx]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [sub_eq_add_neg, add_comm]
  have hxc : Continuous x := hcc.fst
  have hyc : Continuous y := hcc.snd
  -- integrability of z on [0, T]
  have hfinI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
  have hphiI : IntegrableOn (fun t => gphi ι gb (f t)) (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    simp only [gphi]
    refine integrable_finsetSum _ fun k _ => ?_
    exact (((innerSL ℝ (ι (gb.e k))).integrable_comp hfIoc).congr
      (Eventually.of_forall fun t => by simp [real_inner_comm])).smul_const _
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) T) hxc.continuousOn
  have hRxI : IntegrableOn (fun t => gR ι gb (A t) (x t)) (Icc 0 T) := by
    have hm : AEStronglyMeasurable (fun t => gR ι gb (A t) (x t)) (volume.restrict (Icc 0 T)) := by
      simp only [gR_apply]
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      refine AEStronglyMeasurable.smul_const ?_ _
      have h := aesm_cara (clampF A hT.le) (clampF_meas A A' hT.le hA'M hftc)
        (μ := volume.restrict (Icc 0 T)) hxc.aestronglyMeasurable
        (aestronglyMeasurable_const (b := gb.e k))
      refine h.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [clampF_eq A hT.le hs]
    refine (integrable_const ((|M| * ∑ k, ‖gb.e k‖ ^ 2) * Cx)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (gR_norm_le ι gb (hAM t ht) (x t)).trans (by gcongr; exact hCx t ht)
  have hzi : IntegrableOn z (Icc 0 T) := hphiI.sub hRxI
  have hzII : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, IntervalIntegrable z volume s t := fun s hs t ht =>
    (hzi.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hyII : ∀ s t : ℝ, IntervalIntegrable y volume s t := fun s t => hyc.intervalIntegrable s t
  have hT0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have pxy : IsPrim x y 0 T := by
    refine ⟨hyc.integrableOn_Icc, fun s hs t ht => ?_⟩
    rw [hxeq t ht, hxeq s hs, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hyII 0 t) (hyII 0 s)]
  have pyz : IsPrim y z 0 T := by
    refine ⟨hzi, fun s hs t ht => ?_⟩
    rw [hyeq t ht, hyeq s hs, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hzII 0 hT0 t ht) (hzII 0 hT0 s hs)]
  have hx0 : x 0 = g0 := by rw [hxeq 0 hT0]; simp
  have hy0 : y 0 = h0 := by rw [hyeq 0 hT0]; simp
  have hgal : ∀ t, ∀ v ∈ E, inner ℝ (ι (z t)) (ι v) + A t (x t) v = inner ℝ (f t) (ι v) := by
    intro t v hv
    simp only [hz, map_sub, inner_sub_left, gphi_inner, gR_inner, gPr_of_mem ι gb hv]
    ring
  -- invariance of y
  have hzfix : ∀ s, gPr ι gb (z s) = z s := by
    intro s
    simp only [hz, map_sub, gphi, gR_apply, gPr_fix_sum]
  have hyfix : ∀ t ∈ Icc 0 T, gPr ι gb (y t) = y t := by
    intro t ht
    rw [hyeq t ht, map_add, gPr_of_mem ι gb hh0,
      ← (gPr ι gb).intervalIntegral_comp_comm (hzII 0 hT0 t ht)]
    simp_rw [hzfix]
  -- energy identity
  have pιy : IsPrim (fun t => ι (y t)) (fun t => ι (z t)) 0 T := by
    refine ⟨ι.integrable_comp hzi, fun s hs t ht => ?_⟩
    rw [← map_sub, pyz.2 s hs t ht, ι.intervalIntegral_comp_comm (hzII s hs t ht)]
  have pQ := (IsPrim.bilin (innerSL ℝ) hT.le pιy pιy).add
    (IsPrim.form A A' hAM hA'M hmeas hftc hT.le subset_rfl pxy pxy)
  have hcg : ∀ᵐ r ∂(volume.restrict (Icc 0 T)),
      (innerSL ℝ (ι (z r)) (ι (y r)) + innerSL ℝ (ι (y r)) (ι (z r))) +
        (A' r (x r) (x r) + A r (y r) (x r) + A r (x r) (y r)) =
      2 * inner ℝ (f r) (ι (y r)) + A' r (x r) (x r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have e1 : inner ℝ (ι (z r)) (ι (y r)) = inner ℝ (f r) (ι (y r)) - A r (x r) (y r) := by
      have := hgal r (gPr ι gb (y r)) (by
        rw [gPr_apply]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (gb.mem k))
      rw [hyfix r hr] at this; linarith
    simp only [innerSL_apply_apply]
    rw [real_inner_comm (ι (z r)) (ι (y r)), e1, hsymm r hr (y r) (x r)]
    ring
  have pQ' := pQ.congr_deriv hcg
  have hE : ∀ t ∈ Icc 0 T, ‖ι (y t)‖ ^ 2 + A t (x t) (x t) = ‖ι (y 0)‖ ^ 2 + A 0 (x 0) (x 0) +
      ∫ s in (0:ℝ)..t, (2 * inner ℝ (f s) (ι (y s)) + A' s (x s) (x s)) := by
    intro t ht
    have := pQ'.2 0 hT0 t ht
    have e : ∀ a : H, innerSL ℝ a a = ‖a‖ ^ 2 := fun a => by
      rw [← real_inner_self_eq_norm_sq]; rfl
    simp only [e] at this
    linarith
  have hint : IntegrableOn (fun s => 2 * inner ℝ (f s) (ι (y s)) + A' s (x s) (x s)) (Ioo 0 T) :=
    pQ'.1.mono_set Ioo_subset_Icc_self
  have hftc' : ∀ t ∈ Icc 0 T, ι (x t) = ι (x 0) + ∫ s in (0:ℝ)..t, ι (y s) := by
    intro t ht
    rw [ι.intervalIntegral_comp_comm (hyII 0 t), ← map_add, hx0, ← hxeq t ht]
  have hbnd := energy_bound ι hT A A' hθ hM hAM hA'M hcoer x x (fun t => ι (y t)) (fun t => ι (y t))
    f hxc.continuousOn (ι.continuous.comp hyc).continuousOn (ae_eq_refl _) (ae_eq_refl _) hf
    hint hftc' hE
  refine ⟨x, y, z, pxy, pyz, hx0, hy0, hxc, hyc, hgal, fun t ht => ?_⟩
  refine (hbnd t ht).trans ?_
  rw [hx0, hy0]
  have hc0 : 0 ≤ 1 + 2 * |lam| * T + M / θ := by
    have := div_nonneg hM hθ.le; have := abs_nonneg lam; nlinarith
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hc0)) ?_
  have : 0 ≤ ∫ s in Ioo 0 T, ‖f s‖ ^ 2 := integral_nonneg fun s => sq_nonneg _
  positivity

end galN2

end HypW

-- ===== GalC =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace HypW

section weak
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Sequential weak compactness of bounded sets in a separable Hilbert space. -/
theorem weak_subseq [SecondCountableTopology X] (x : ℕ → X) (R : ℝ) (hb : ∀ k, ‖x k‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : X, ∀ z : X,
      Tendsto (fun k => inner ℝ z (x (φ k))) atTop (𝓝 (inner ℝ z y)) := by
  have : TopologicalSpace.SeparableSpace X := inferInstance
  have hseq := WeakDual.isSeqCompact_closedBall ℝ X (0 : StrongDual ℝ X) R
  have hmem : ∀ k, (StrongDual.toWeakDual (innerSL ℝ (x k)) : WeakDual ℝ X) ∈
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R) := by
    intro k
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    simpa only [StrongDual.toStrongDual_toWeakDual, innerSL_apply_norm] using hb k
  have hob12 := hseq hmem
  obtain ⟨ℓ, -, φ, hφ, hlim⟩ := hob12
  refine ⟨φ, hφ, (InnerProductSpace.toDual ℝ X).symm (WeakDual.toStrongDual ℓ), fun z => ?_⟩
  have h1 := (WeakDual.eval_continuous z).tendsto ℓ |>.comp hlim
  have h2 : ∀ k, (StrongDual.toWeakDual (innerSL ℝ (x (φ k))) : WeakDual ℝ X) z
      = inner ℝ z (x (φ k)) := by
    intro k; simp only [StrongDual.toWeakDual_apply, coe_innerSL_apply, real_inner_comm]
  have h3 : ℓ z =
      inner ℝ z ((InnerProductSpace.toDual ℝ X).symm (WeakDual.toStrongDual ℓ)) := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← h3]
  simpa only [Function.comp_def, h2] using h1

lemma norm_le_of_weak {x : ℕ → X} {y : X} {b : ℝ}
    (hw : ∀ z : X, Tendsto (fun k => inner ℝ z (x k)) atTop (𝓝 (inner ℝ z y)))
    (hb : Tendsto (fun k => ‖x k‖) atTop (𝓝 b)) : ‖y‖ ≤ b := by
  have h1 : Tendsto (fun k => inner ℝ y (x k)) atTop (𝓝 (‖y‖ ^ 2)) := by
    simpa only [inner_self_eq_norm_sq_to_K, Real.ringHom_apply] using hw y
  have h2 : Tendsto (fun k => ‖y‖ * ‖x k‖) atTop (𝓝 (‖y‖ * b)) := hb.const_mul _
  have h3 : ‖y‖ ^ 2 ≤ ‖y‖ * b :=
    le_of_tendsto_of_tendsto' h1 h2 (fun k => real_inner_le_norm _ _)
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [← h]; exact ge_of_tendsto' hb (fun k => norm_nonneg _)
  · nlinarith

end weak

section lpfun
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure ℝ}

lemma inner_toLp {f g : ℝ → V} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t, inner ℝ (f t) (g t) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2]

theorem weak_subseq_fun [TopologicalSpace.SeparableSpace V] [IsFiniteMeasure μ]
    (x : ℕ → ℝ → V) (hx : ∀ k, MemLp (x k) 2 μ) (R : ℝ)
    (hb : ∀ k, (eLpNorm (x k) 2 μ).toReal ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℝ → V, StronglyMeasurable y ∧ MemLp y 2 μ ∧
      ∀ Z : ℝ → V, MemLp Z 2 μ →
        Tendsto (fun k => ∫ t, inner ℝ (Z t) (x (φ k) t) ∂μ) atTop
          (𝓝 (∫ t, inner ℝ (Z t) (y t) ∂μ)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨h2⟩
  have hob13 := weak_subseq (X := Lp V 2 μ) (fun k => (hx k).toLp (x k)) R
    (fun k => by rw [Lp.norm_toLp]; exact hb k)
  obtain ⟨φ, hφ, ylim, hlim⟩ := hob13
  refine ⟨φ, hφ, ⇑ylim, Lp.stronglyMeasurable ylim, Lp.memLp ylim, fun Z hZ => ?_⟩
  have := hlim (hZ.toLp Z)
  have e1 : ∀ k, inner ℝ (hZ.toLp Z) ((hx (φ k)).toLp (x (φ k))) =
      ∫ t, inner ℝ (Z t) (x (φ k) t) ∂μ := fun k => inner_toLp hZ (hx (φ k))
  have e2 : inner ℝ (hZ.toLp Z) ylim = ∫ t, inner ℝ (Z t) (ylim t) ∂μ := by
    have := inner_toLp hZ (Lp.memLp ylim)
    rwa [Lp.toLp_coeFn] at this
  simpa only [e1, e2] using this

end lpfun

section galH
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma memLp_of_contOn' {X : Type*} [NormedAddCommGroup X] {T : ℝ} {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 T)) : MemLp f 2 (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hm : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) :=
    (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have htop : MemLp f ⊤ (volume.restrict (Ioo 0 T)) := by
    refine memLp_top_of_bound hm C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  exact htop.mono_exponent le_top

lemma IsPrim.clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {f f' : ℝ → X} {a b : ℝ}
    (hf : IsPrim f f' a b) (L : X →L[ℝ] Y) : IsPrim (fun t => L (f t)) (fun t => L (f' t)) a b := by
  refine ⟨L.integrable_comp hf.1, fun s hs t ht => ?_⟩
  rw [← map_sub, hf.2 s hs t ht, L.intervalIntegral_comp_comm (hf.intervalIntegrable hs ht)]

lemma ibp_scalar {F F' φ φ' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hF : IsPrim F F' 0 T)
    (hφ : IsPrim φ φ' 0 T) :
    ∫ t in (0:ℝ)..T, (φ' t * F t + φ t * F' t) = φ T * F T - φ 0 * F 0 := by
  have := (IsPrim.bilin (ContinuousLinearMap.mul ℝ ℝ) hT hφ hF).2 0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩
  simpa using this.symm

lemma isPrim_affine {T : ℝ} (hT : 0 < T) :
    IsPrim (fun t => 1 - t / T) (fun _ => -1 / T) 0 T := by
  refine ⟨integrableOn_const (by simp), fun s _ t _ => ?_⟩
  simp; ring

lemma isPrim_test {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a b : ℝ) : IsPrim φ (deriv φ) a b := by
  have hd : ∀ x, HasDerivAt φ (deriv φ x) x :=
    fun x => (hφ.differentiable (by simp) x).hasDerivAt
  have hc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  refine ⟨hc.integrableOn_Icc, fun s _ t _ => ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]

/-- Riesz representative of `x ↦ A t x v`. -/
noncomputable def rv {T M : ℝ} (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hT : 0 ≤ T) (v : V) (t : ℝ) : V :=
  (InnerProductSpace.toDual ℝ V).symm ((clampF A hT t).flip v)

lemma rv_inner {T M : ℝ} (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hT : 0 ≤ T) (v : V) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : V) : inner ℝ (rv (M := M) A hT v t) x = A t x v := by
  rw [rv, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply, clampF_eq A hT ht]

lemma rv_cont {T M : ℝ} {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ} (hF : FormHyp T M A A') (hT : 0 ≤ T)
    (v : V) : Continuous (rv (M := M) A hT v) := by
  refine (InnerProductSpace.toDual ℝ V).symm.continuous.comp ?_
  have hL : LipschitzWith (Real.toNNReal (|M| * ‖v‖)) (fun t => (clampF A hT t).flip v) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
    have h1 := form_lip A A' hF.hA'M hF.hftc (projIcc 0 T hT t).2 (projIcc 0 T hT s).2 x v
    simp only [clampF]
    refine h1.trans ?_
    have h2 : |((projIcc 0 T hT s : ℝ)) - (projIcc 0 T hT t : ℝ)| ≤ dist s t := by
      rw [← Real.dist_eq]
      have := (LipschitzWith.projIcc (a := (0:ℝ)) (b := T) hT).dist_le_mul s t
      simpa [Subtype.dist_eq] using this
    have hM := le_abs_self M
    calc M * |((projIcc 0 T hT s : ℝ)) - (projIcc 0 T hT t : ℝ)| * ‖x‖ * ‖v‖
        ≤ |M| * dist s t * ‖x‖ * ‖v‖ := by gcongr
      _ = |M| * ‖v‖ * dist s t * ‖x‖ := by ring
  exact hL.continuous

end galH

end HypW

-- ===== GalD =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HypW

section galD
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma ioo_eq_interval {T : ℝ} (hT : 0 ≤ T) (F : ℝ → ℝ) :
    ∫ t in Ioo 0 T, F t = ∫ t in (0:ℝ)..T, F t := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]

/-- Continuous-on-`[0,T]` scalar times a fixed vector is in `L²(0,T)`. -/
lemma memLp_smul_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) (x : X) :
    MemLp (fun t => φ t • x) 2 (volume.restrict (Ioo 0 T)) :=
  memLp_of_contOn' (hφ.smul continuousOn_const)

lemma int_inner_fn {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {μ : Measure ℝ}
    {f g : ℝ → X} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t => inner ℝ (f t) (g t)) μ := by
  have := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine this.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
  rw [h1, h2]

theorem lim_a (ι : V →L[ℝ] H) {T : ℝ} (hT : 0 < T) {X Y : ℕ → ℝ → V}
    (hp : ∀ k, IsPrim (X k) (Y k) 0 T) {g0 : ℕ → V} (hX0 : ∀ k, X k 0 = g0 k) {g : V}
    (hg : Tendsto g0 atTop (𝓝 g)) {u : ℝ → V} {w : ℝ → H}
    (hXL : ∀ k, MemLp (X k) 2 (volume.restrict (Ioo 0 T)))
    (hYL : ∀ k, MemLp (fun t => ι (Y k t)) 2 (volume.restrict (Ioo 0 T)))
    (huL : MemLp u 2 (volume.restrict (Ioo 0 T))) (hwL : MemLp w 2 (volume.restrict (Ioo 0 T)))
    (hcX : ∀ Z : ℝ → V, MemLp Z 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k => ∫ t, inner ℝ (Z t) (X k t) ∂(volume.restrict (Ioo 0 T))) atTop
        (𝓝 (∫ t, inner ℝ (Z t) (u t) ∂(volume.restrict (Ioo 0 T)))))
    (hcY : ∀ Z : ℝ → H, MemLp Z 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k => ∫ t, inner ℝ (Z t) (ι (Y k t)) ∂(volume.restrict (Ioo 0 T))) atTop
        (𝓝 (∫ t, inner ℝ (Z t) (w t) ∂(volume.restrict (Ioo 0 T)))))
    {φ φ' : ℝ → ℝ} (hφ : IsPrim φ φ' 0 T) (hφ'c : ContinuousOn φ' (Icc 0 T)) (hφT : φ T = 0)
    (h0 : H) :
    (∫ t in Ioo 0 T, φ' t * inner ℝ h0 (ι (u t))) + (∫ t in Ioo 0 T, φ t * inner ℝ h0 (w t)) =
      -(φ 0 * inner ℝ h0 (ι g)) := by
  have hφc : ContinuousOn φ (Icc 0 T) := hφ.continuousOn
  set Z1 : ℝ → V := fun t => φ' t • (ContinuousLinearMap.adjoint ι) h0
  set Z2 : ℝ → H := fun t => φ t • h0
  have hZ1 : MemLp Z1 2 (volume.restrict (Ioo 0 T)) := memLp_smul_const hφ'c _
  have hZ2 : MemLp Z2 2 (volume.restrict (Ioo 0 T)) := memLp_smul_const hφc _
  have e1 : ∀ (v : V) t, inner ℝ (Z1 t) v = φ' t * inner ℝ h0 (ι v) := by
    intro v t; simp [Z1, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  have e2 : ∀ (v : H) t, inner ℝ (Z2 t) v = φ t * inner ℝ h0 v := by
    intro v t; simp [Z2, inner_smul_left]
  have l1 := hcX Z1 hZ1
  have l2 := hcY Z2 hZ2
  simp only [e1, e2] at l1 l2
  have hk : ∀ k, (∫ t in Ioo 0 T, φ' t * inner ℝ h0 (ι (X k t))) +
      (∫ t in Ioo 0 T, φ t * inner ℝ h0 (ι (Y k t))) = -(φ 0 * inner ℝ h0 (ι (g0 k))) := by
    intro k
    have hF := (hp k).clm ((innerSL ℝ h0).comp ι)
    have hibp := ibp_scalar hT.le hF hφ
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hφT, zero_mul, zero_sub,
      hX0 k] at hibp
    have i1 : IntegrableOn (fun t => φ' t * inner ℝ h0 (ι (X k t))) (Ioo 0 T) :=
      (int_inner_fn hZ1 (hXL k)).congr (Eventually.of_forall fun t => e1 _ t)
    have i2 : IntegrableOn (fun t => φ t * inner ℝ h0 (ι (Y k t))) (Ioo 0 T) :=
      (int_inner_fn hZ2 (hYL k)).congr (Eventually.of_forall fun t => e2 _ t)
    rw [ioo_eq_interval hT.le, ioo_eq_interval hT.le,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 i1)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 i2)]
    rw [hibp]
  have l3 : Tendsto (fun k => -(φ 0 * inner ℝ h0 (ι (g0 k)))) atTop (𝓝 (-(φ 0 * inner ℝ h0 (ι g)))) :=
    ((((innerSL ℝ h0).continuous.tendsto _).comp ((ι.continuous.tendsto g).comp hg)).const_mul
      (φ 0)).neg
  refine tendsto_nhds_unique (l1.add l2) ?_
  simpa only [hk] using l3

set_option maxHeartbeats 1000000 in
theorem lim_b (ι : V →L[ℝ] H) {T M : ℝ} (hT : 0 < T) {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    (hF : FormHyp T M A A') {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {X Y Zs : ℕ → ℝ → V} (hp : ∀ k, IsPrim (Y k) (Zs k) 0 T) {h0 : ℕ → V}
    (hY0 : ∀ k, Y k 0 = h0 k) {h : H} (hh : Tendsto (fun k => ι (h0 k)) atTop (𝓝 h))
    {u : ℝ → V} {w : ℝ → H} (v : V)
    (hgal : ∀ᶠ k in atTop, ∀ t, inner ℝ (ι (Zs k t)) (ι v) + A t (X k t) v = inner ℝ (f t) (ι v))
    (hXL : ∀ k, MemLp (X k) 2 (volume.restrict (Ioo 0 T)))
    (hYL : ∀ k, MemLp (fun t => ι (Y k t)) 2 (volume.restrict (Ioo 0 T)))
    (huL : MemLp u 2 (volume.restrict (Ioo 0 T))) (hwL : MemLp w 2 (volume.restrict (Ioo 0 T)))
    (hcX : ∀ Z : ℝ → V, MemLp Z 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k => ∫ t, inner ℝ (Z t) (X k t) ∂(volume.restrict (Ioo 0 T))) atTop
        (𝓝 (∫ t, inner ℝ (Z t) (u t) ∂(volume.restrict (Ioo 0 T)))))
    (hcY : ∀ Z : ℝ → H, MemLp Z 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k => ∫ t, inner ℝ (Z t) (ι (Y k t)) ∂(volume.restrict (Ioo 0 T))) atTop
        (𝓝 (∫ t, inner ℝ (Z t) (w t) ∂(volume.restrict (Ioo 0 T)))))
    {φ φ' : ℝ → ℝ} (hφ : IsPrim φ φ' 0 T) (hφ'c : ContinuousOn φ' (Icc 0 T)) (hφT : φ T = 0) :
    (∫ t in Ioo 0 T, φ' t * inner ℝ (ι v) (w t)) +
      (∫ t in Ioo 0 T, φ t * (inner ℝ (f t) (ι v) - A t (u t) v)) =
      -(φ 0 * inner ℝ (ι v) h) := by
  have hφc : ContinuousOn φ (Icc 0 T) := hφ.continuousOn
  set Z1 : ℝ → H := fun t => φ' t • ι v
  set Z2 : ℝ → H := fun t => φ t • ι v
  set Z3 : ℝ → V := fun t => φ t • rv (M := M) A hT.le v t
  have hZ1 : MemLp Z1 2 (volume.restrict (Ioo 0 T)) := memLp_smul_const hφ'c _
  have hZ2 : MemLp Z2 2 (volume.restrict (Ioo 0 T)) := memLp_smul_const hφc _
  have hZ3 : MemLp Z3 2 (volume.restrict (Ioo 0 T)) :=
    memLp_of_contOn' (hφc.smul (rv_cont hF hT.le v).continuousOn)
  have e1 : ∀ (z : H) t, inner ℝ (Z1 t) z = φ' t * inner ℝ (ι v) z := by
    intro z t; simp [Z1, inner_smul_left]
  have e2 : ∀ (z : H) t, inner ℝ (Z2 t) z = φ t * inner ℝ (ι v) z := by
    intro z t; simp [Z2, inner_smul_left]
  have e3 : ∀ (x : V) t, t ∈ Icc 0 T → inner ℝ (Z3 t) x = φ t * A t x v := by
    intro x t ht; simp [Z3, inner_smul_left, rv_inner A hT.le v ht]
  have hIoo : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => Ioo_subset_Icc_self ht
  have l1 := hcY Z1 hZ1
  simp only [e1] at l1
  have l3 := hcX Z3 hZ3
  have l3' : Tendsto (fun k => ∫ t in Ioo 0 T, φ t * A t (X k t) v) atTop
      (𝓝 (∫ t in Ioo 0 T, φ t * A t (u t) v)) := by
    have c1 : ∀ k, ∫ t, inner ℝ (Z3 t) (X k t) ∂(volume.restrict (Ioo 0 T)) =
        ∫ t in Ioo 0 T, φ t * A t (X k t) v :=
      fun k => integral_congr_ae (hIoo.mono fun t ht => e3 _ t ht)
    have c2 : ∫ t, inner ℝ (Z3 t) (u t) ∂(volume.restrict (Ioo 0 T)) =
        ∫ t in Ioo 0 T, φ t * A t (u t) v := integral_congr_ae (hIoo.mono fun t ht => e3 _ t ht)
    simpa only [c1, c2] using l3
  have iF : IntegrableOn (fun t => φ t * inner ℝ (f t) (ι v)) (Ioo 0 T) :=
    (int_inner_fn hZ2 hf).congr (Eventually.of_forall fun t => by
      simp only [e2]; rw [real_inner_comm])
  have iA : ∀ x : ℝ → V, MemLp x 2 (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun t => φ t * A t (x t) v) (Ioo 0 T) := fun x hx =>
    (int_inner_fn hZ3 hx).congr (hIoo.mono fun t ht => e3 _ t ht)
  have hk : ∀ᶠ k in atTop, (∫ t in Ioo 0 T, φ' t * inner ℝ (ι v) (ι (Y k t))) +
      ((∫ t in Ioo 0 T, φ t * inner ℝ (f t) (ι v)) - ∫ t in Ioo 0 T, φ t * A t (X k t) v) =
      -(φ 0 * inner ℝ (ι v) (ι (h0 k))) := by
    filter_upwards [hgal] with k hk
    have hG := ((hp k).clm ((innerSL ℝ (ι v)).comp ι)).congr_deriv
      (g' := fun t => inner ℝ (f t) (ι v) - A t (X k t) v) (Eventually.of_forall fun t => by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        rw [real_inner_comm]; linarith [hk t])
    have hibp := ibp_scalar hT.le hG hφ
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hφT, zero_mul, zero_sub,
      hY0 k] at hibp
    have i1 : IntegrableOn (fun t => φ' t * inner ℝ (ι v) (ι (Y k t))) (Ioo 0 T) :=
      (int_inner_fn hZ1 (hYL k)).congr (Eventually.of_forall fun t => e1 _ t)
    have i2 : IntegrableOn (fun t => φ t * (inner ℝ (f t) (ι v) - A t (X k t) v)) (Ioo 0 T) :=
      (iF.sub (iA _ (hXL k))).congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
    have hsplit : ∫ t in Ioo 0 T, φ t * (inner ℝ (f t) (ι v) - A t (X k t) v) =
        (∫ t in Ioo 0 T, φ t * inner ℝ (f t) (ι v)) - ∫ t in Ioo 0 T, φ t * A t (X k t) v := by
      rw [← integral_sub iF (iA _ (hXL k))]; congr 1; ext t; ring
    rw [← hsplit, ioo_eq_interval hT.le, ioo_eq_interval hT.le,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 i1)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 i2)]
    exact hibp
  have lR : Tendsto (fun k => -(φ 0 * inner ℝ (ι v) (ι (h0 k)))) atTop
      (𝓝 (-(φ 0 * inner ℝ (ι v) h))) :=
    ((((innerSL ℝ (ι v)).continuous.tendsto _).comp hh).const_mul (φ 0)).neg
  have lL := l1.add ((tendsto_const_nhds (x := ∫ t in Ioo 0 T, φ t * inner ℝ (f t) (ι v))).sub l3')
  have hsplit : ∫ t in Ioo 0 T, φ t * (inner ℝ (f t) (ι v) - A t (u t) v) =
      (∫ t in Ioo 0 T, φ t * inner ℝ (f t) (ι v)) - ∫ t in Ioo 0 T, φ t * A t (u t) v := by
    rw [← integral_sub iF (iA _ huL)]; congr 1; ext t; ring
  rw [hsplit]
  have := tendsto_nhds_unique (lL.congr' (hk.mono fun k hk => hk)) lR
  linarith

end galD

end HypW

-- ===== GalE =====

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace HypW

open HunterPDE.Hyperbolic

section galE
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

lemma eLpNorm_toReal_le_of_bound {X : Type*} [NormedAddCommGroup X] {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → X} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C) :
    (eLpNorm f 2 (volume.restrict (Ioo 0 T))).toReal ≤ Real.sqrt T * C := by
  have h1 := eLpNorm_le_of_ae_bound (μ := volume.restrict (Ioo 0 T)) (p := 2) (f := f) (C := C)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hb t (Ioo_subset_Icc_self ht))
  have hμ : (volume.restrict (Ioo 0 T)) univ = ENNReal.ofReal T := by
    simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioo]
  rw [hμ, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hT (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)] at h1
  rw [show T ^ (2:ℝ)⁻¹ = Real.sqrt T by rw [Real.sqrt_eq_rpow, one_div] ] at h1
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

set_option maxHeartbeats 4000000 in
theorem gal_main (ι : V →L[ℝ] H) (hι : Function.Injective ι) (hdense : DenseRange ι)
    (T : ℝ) (hT : 0 < T) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M θ lam : ℝ) (hθ : 0 < θ)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (f : ℝ → H) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (g : V) (h : H) :
    ∃ (u : ℝ → V) (u_t : ℝ → H) (u_tt : ℝ → StrongDual ℝ V),
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧ MemLp u_t 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp u_tt 2 (volume.restrict (Ioo 0 T)) ∧
      HasWeakTimeDeriv T (fun t => ι (u t)) u_t ∧
      HasWeakTimeDeriv T (fun t => (innerSL ℝ (u_t t)).comp ι) u_tt ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : V,
        u_tt t v + A t (u t) v = inner ℝ (f t) (ι v)) ∧
      (∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), U t = ι (u t)) ∧ U 0 = ι g) ∧
      (∃ W : ℝ → StrongDual ℝ V, ContinuousOn W (Icc 0 T) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), W t = (innerSL ℝ (u_t t)).comp ι) ∧
        W 0 = (innerSL ℝ h).comp ι) := by
  set μ := volume.restrict (Ioo (0:ℝ) T) with hμ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  set M1 := |M| with hM1
  have hM10 : 0 ≤ M1 := abs_nonneg M
  have hAM1 : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M1 * ‖x‖ * ‖y‖ := fun t ht x y =>
    (hAM t ht x y).trans (by gcongr; exact le_abs_self M)
  have hA'M1 : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M1 * ‖x‖ * ‖y‖ := fun t ht x y =>
    (hA'M t ht x y).trans (by gcongr; exact le_abs_self M)
  have hFH : FormHyp T M1 A A' := ⟨hAM1, hA'M1, hsymm, hmeas, hftc⟩
  have hT0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  -- Galerkin data
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V
  set E := gsp d with hE
  have gb : ∀ N, GBasis ι (E N) := fun N => (exists_gbasis ι hι (E N)).some
  set gN : ℕ → V := fun N => (E N).starProjection g with hgN
  have hgNmem : ∀ N, gN N ∈ E N := fun N => (E N).starProjection_apply_mem g
  have hgNle : ∀ N, ‖gN N‖ ≤ ‖g‖ := fun N => (E N).norm_starProjection_apply_le g
  have hgNlim : Tendsto gN atTop (𝓝 g) :=
    Submodule.starProjection_tendsto_self E (gsp_mono d) g (gsp_dense d hd)
  have hhex : ∀ N, ∃ y ∈ E N, ι y = (hsp ι d N).starProjection h := fun N =>
    Submodule.mem_map.1 ((hsp ι d N).starProjection_apply_mem h)
  choose hN hNmem hNeq using hhex
  have hhNle : ∀ N, ‖ι (hN N)‖ ≤ ‖h‖ := fun N => by
    rw [hNeq]; exact (hsp ι d N).norm_starProjection_apply_le h
  have hhNlim : Tendsto (fun N => ι (hN N)) atTop (𝓝 h) := by
    simp_rw [hNeq]
    exact Submodule.starProjection_tendsto_self (hsp ι d) (hsp_mono ι d) h
      (hsp_dense ι hdense d hd)
  have hG := fun N => galerkin_N ι T hT A A' M1 θ lam hθ hM10 hAM1 hA'M1 hsymm hcoer hmeas hftc
    f hf (gb N) (gN N) (hN N) (hgNmem N) (hNmem N)
  choose x y z hxy hyz hx0 hy0 hxc hyc hgal hbnd using hG
  set B0 := (‖h‖ ^ 2 + (M1 + 2 * |lam| * ‖ι‖ ^ 2) * ‖g‖ ^ 2 + ∫ s in Ioo 0 T, ‖f s‖ ^ 2) *
    Real.exp ((1 + 2 * |lam| * T + M1 / θ) * T) with hB0
  have hb : ∀ N, ∀ t ∈ Icc 0 T, ‖ι (y N t)‖ ^ 2 + θ * ‖x N t‖ ^ 2 ≤ B0 := by
    intro N t ht
    refine (hbnd N t ht).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hhNle N) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hgNle N) 2
    have h3 : 0 ≤ M1 + 2 * |lam| * ‖ι‖ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have hB00 : 0 ≤ B0 := (sq_nonneg _).trans ((le_add_of_nonneg_right
    (mul_nonneg hθ.le (sq_nonneg _))).trans (hb 0 0 hT0))
  have hxb : ∀ N, ∀ t ∈ Icc 0 T, ‖x N t‖ ≤ Real.sqrt (B0 / θ) := by
    intro N t ht
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hθ]
    nlinarith [hb N t ht, sq_nonneg ‖ι (y N t)‖]
  have hyb : ∀ N, ∀ t ∈ Icc 0 T, ‖ι (y N t)‖ ≤ Real.sqrt B0 := by
    intro N t ht
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [hb N t ht, mul_nonneg hθ.le (sq_nonneg ‖x N t‖)]
  have hxL : ∀ N, MemLp (x N) 2 μ := fun N => memLp_of_contOn' (hxc N).continuousOn
  have hyL : ∀ N, MemLp (fun t => ι (y N t)) 2 μ := fun N =>
    memLp_of_contOn' (ι.continuous.comp (hyc N)).continuousOn
  obtain ⟨φ1, hφ1, u, hum, hu2, hc1⟩ := weak_subseq_fun (μ := μ) x hxL _
    (fun k => eLpNorm_toReal_le_of_bound hT.le (Real.sqrt_nonneg _) (hxb k))
  obtain ⟨φ2, hφ2, w, hwm, hw2, hc2⟩ := weak_subseq_fun (μ := μ)
    (fun k t => ι (y (φ1 k) t)) (fun k => hyL _) _
    (fun k => eLpNorm_toReal_le_of_bound hT.le (Real.sqrt_nonneg _) (hyb (φ1 k)))
  set ψ : ℕ → ℕ := fun k => φ1 (φ2 k) with hψ
  have hψm : StrictMono ψ := hφ1.comp hφ2
  have hcX : ∀ Z : ℝ → V, MemLp Z 2 μ →
      Tendsto (fun k => ∫ t, inner ℝ (Z t) (x (ψ k) t) ∂μ) atTop (𝓝 (∫ t, inner ℝ (Z t) (u t) ∂μ)) :=
    fun Z hZ => (hc1 Z hZ).comp hφ2.tendsto_atTop
  have hcY : ∀ Z : ℝ → H, MemLp Z 2 μ →
      Tendsto (fun k => ∫ t, inner ℝ (Z t) (ι (y (ψ k) t)) ∂μ) atTop
        (𝓝 (∫ t, inner ℝ (Z t) (w t) ∂μ)) := hc2
  have hψk : ∀ j : ℕ, ∀ᶠ k in atTop, j < ψ k := fun j => hψm.tendsto_atTop.eventually_gt_atTop j
  have hgalv : ∀ j, ∀ᶠ k in atTop, ∀ t, inner ℝ (ι (z (ψ k) t)) (ι (d j)) +
      A t (x (ψ k) t) (d j) = inner ℝ (f t) (ι (d j)) := fun j =>
    (hψk (j + 1)).mono fun k hk t => hgal (ψ k) t (d j) (d_mem_gsp d (by omega))
  have hx0' : ∀ k, x (ψ k) 0 = gN (ψ k) := fun k => hx0 _
  have hy0' : ∀ k, y (ψ k) 0 = hN (ψ k) := fun k => hy0 _
  have hgψ : Tendsto (fun k => gN (ψ k)) atTop (𝓝 g) := hgNlim.comp hψm.tendsto_atTop
  have hhψ : Tendsto (fun k => ι (hN (ψ k))) atTop (𝓝 h) := hhNlim.comp hψm.tendsto_atTop
  -- second derivative
  set utt : ℝ → StrongDual ℝ V := fun t => jE ι (f t) - A t (u t) with hutt
  have hutteq : ∀ t v, utt t v + A t (u t) v = inner ℝ (f t) (ι v) := by
    intro t v; simp [hutt, jE_apply]
  have huttm : AEStronglyMeasurable utt μ := by
    have hg : Continuous (fun q : ℝ × V => clampF A hT.le q.1 q.2) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := StrongDual ℝ V)).continuous.comp
        (((hFH.clampF_cont hT.le).comp continuous_fst).prodMk continuous_snd)
    have hm : AEStronglyMeasurable (fun t => clampF A hT.le t (u t)) μ :=
      hg.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hum.aestronglyMeasurable)
    refine ((jE ι).continuous.comp_aestronglyMeasurable hf.1).sub (hm.congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [clampF_eq A hT.le (Ioo_subset_Icc_self ht)]
  have huttL : MemLp utt 2 μ := by
    refine MemLp.of_le ((hf.norm.const_mul ‖jE ι‖).add (hu2.norm.const_mul M1)) huttm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := hFH.opNorm_le (Ioo_subset_Icc_self ht) (u t)
    rw [abs_of_nonneg hM10] at h1
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    calc ‖utt t‖ ≤ ‖jE ι (f t)‖ + ‖A t (u t)‖ := norm_sub_le _ _
      _ ≤ ‖jE ι‖ * ‖f t‖ + M1 * ‖u t‖ := add_le_add ((jE ι).le_opNorm _) h1
  have huI : IntegrableOn (fun t => ι (u t)) (Ioo 0 T) := (ι.comp_memLp' hu2).integrable (by norm_num)
  have hwI : IntegrableOn w (Ioo 0 T) := hw2.integrable (by norm_num)
  have huttI : IntegrableOn utt (Ioo 0 T) := huttL.integrable (by norm_num)
  have hjwI : IntegrableOn (fun t => jE ι (w t)) (Ioo 0 T) := (jE ι).integrable_comp hwI
  -- useful facts on test functions
  have tz : ∀ φ : ℝ → ℝ, tsupport φ ⊆ Ioo 0 T → φ 0 = 0 ∧ φ T = 0 := fun φ hφt =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => by simpa using (hφt h).1,
     image_eq_zero_of_notMem_tsupport fun h => by simpa using (hφt h).2⟩
  have dc : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → ContinuousOn (deriv φ) (Icc 0 T) := fun φ hφ =>
    (hφ.continuous_deriv (by simp)).continuousOn
  -- (2) the first weak derivative
  have hd1 : HasWeakTimeDeriv T (fun t => ι (u t)) w := by
    refine ⟨huI.locallyIntegrableOn, hwI.locallyIntegrableOn, fun φ hφ hφs hφt => ?_⟩
    obtain ⟨h0', hT'⟩ := tz φ hφt
    have hdt : tsupport (deriv φ) ⊆ Ioo 0 T := (tsupport_deriv_subset).trans hφt
    have i1 := smul_integrableOn huI.locallyIntegrableOn (hφ.continuous_deriv (by simp)) hφs.deriv hdt
    have i2 := smul_integrableOn hwI.locallyIntegrableOn hφ.continuous hφs hφt
    refine ext_inner_left ℝ fun h0 => ?_
    rw [← integral_inner i1, inner_neg_right, ← integral_inner i2]
    have := lim_a ι hT (X := fun k => x (ψ k)) (Y := fun k => y (ψ k)) (fun k => hxy _) hx0' hgψ
      (fun k => hxL _) (fun k => hyL _) hu2 hw2 hcX hcY (isPrim_test hφ 0 T) (dc φ hφ) hT' h0
    simp only [inner_smul_right, h0', zero_mul, neg_zero] at this ⊢
    linarith
  -- (3) the second weak derivative
  have hd2 : HasWeakTimeDeriv T (fun t => (innerSL ℝ (w t)).comp ι) utt := by
    refine ⟨hjwI.locallyIntegrableOn, huttI.locallyIntegrableOn, fun φ hφ hφs hφt => ?_⟩
    obtain ⟨h0', hT'⟩ := tz φ hφt
    have hdt : tsupport (deriv φ) ⊆ Ioo 0 T := (tsupport_deriv_subset).trans hφt
    have i1 := smul_integrableOn hjwI.locallyIntegrableOn (hφ.continuous_deriv (by simp))
      hφs.deriv hdt
    have i2 := smul_integrableOn huttI.locallyIntegrableOn hφ.continuous hφs hφt
    have heq : ∀ j, (∫ t in Ioo 0 T, deriv φ t • jE ι (w t)) (d j) =
        (-∫ t in Ioo 0 T, φ t • utt t) (d j) := by
      intro j
      rw [neg_apply, ContinuousLinearMap.integral_apply i1,
        ContinuousLinearMap.integral_apply i2]
      have := lim_b ι hT hFH hf (X := fun k => x (ψ k)) (Y := fun k => y (ψ k))
        (Zs := fun k => z (ψ k)) (fun k => hyz _) hy0' hhψ (d j) (hgalv j) (fun k => hxL _)
        (fun k => hyL _) hu2 hw2 hcX hcY (isPrim_test hφ 0 T) (dc φ hφ) hT'
      simp only [h0', zero_mul, neg_zero] at this
      have e1 : ∀ t, (deriv φ t • jE ι (w t)) (d j) = deriv φ t * inner ℝ (ι (d j)) (w t) := by
        intro t; simp [jE_apply, real_inner_comm]
      have e2 : ∀ t, (φ t • utt t) (d j) = φ t * (inner ℝ (f t) (ι (d j)) - A t (u t) (d j)) := by
        intro t; simp [hutt, jE_apply]
      simp only [e1, e2]
      linarith
    have := hd.equalizer (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
      (funext heq)
    exact DFunLike.coe_injective this
  -- (5) the initial value of u
  obtain ⟨ℓH, hℓH⟩ := sep_hilbert (H := H)
  obtain ⟨ℓV, hℓV⟩ := sep_dual (V := V)
  obtain ⟨c1, hc1'⟩ := vec_dbr ℓH hℓH hT hd1 huI hwI
  obtain ⟨c2, hc2'⟩ := vec_dbr ℓV hℓV hT hd2 hjwI huttI
  have hwIcc : IntegrableOn w (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := w) enorm_ne_top enorm_ne_top).2 hwI
  have huttIcc : IntegrableOn utt (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := utt) enorm_ne_top enorm_ne_top).2 huttI
  set U : ℝ → H := fun t => c1 + ∫ s in (0:ℝ)..t, w s with hU
  set W : ℝ → StrongDual ℝ V := fun t => c2 + ∫ s in (0:ℝ)..t, utt s with hW
  have pU : IsPrim U w 0 T := by
    refine ⟨hwIcc, fun s hs t ht => ?_⟩
    simp only [hU]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hwIcc.mono_set (uIcc_subset_Icc hT0 ht)).intervalIntegrable
      (hwIcc.mono_set (uIcc_subset_Icc hT0 hs)).intervalIntegrable]
  have pW : IsPrim W utt 0 T := by
    refine ⟨huttIcc, fun s hs t ht => ?_⟩
    simp only [hW]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (huttIcc.mono_set (uIcc_subset_Icc hT0 ht)).intervalIntegrable
      (huttIcc.mono_set (uIcc_subset_Icc hT0 hs)).intervalIntegrable]
  have hU0 : U 0 = c1 := by simp [hU]
  have hW0 : W 0 = c2 := by simp [hW]
  have pφ := isPrim_affine hT
  have hφT : (fun t : ℝ => 1 - t / T) T = 0 := by simp [hT.ne']
  have hφ'c : ContinuousOn (fun _ : ℝ => -1 / T) (Icc 0 T) := continuousOn_const
  have hc1g : c1 = ι g := by
    refine ext_inner_left ℝ fun h0 => ?_
    have l := lim_a ι hT (X := fun k => x (ψ k)) (Y := fun k => y (ψ k)) (fun k => hxy _) hx0' hgψ
      (fun k => hxL _) (fun k => hyL _) hu2 hw2 hcX hcY pφ hφ'c hφT h0
    have ib := ibp_scalar hT.le (pU.clm (innerSL ℝ h0)) pφ
    simp only [innerSL_apply_apply, hφT, zero_mul, zero_sub, hU0] at ib
    have e : ∫ t in Ioo 0 T, (-1 / T) * inner ℝ h0 (ι (u t)) =
        ∫ t in Ioo 0 T, (-1 / T) * inner ℝ h0 (U t) := by
      refine integral_congr_ae ?_
      filter_upwards [hc1'] with t ht
      simp only [hU, ht]
    have cU : ContinuousOn (fun t => inner ℝ h0 (U t)) (Icc 0 T) :=
      continuousOn_const.inner pU.continuousOn
    have iX : IntervalIntegrable (fun t => (-1 / T) * inner ℝ h0 (U t)) volume 0 T :=
      ((continuousOn_const.mul cU).mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
    have iY : IntegrableOn (fun t => (1 - t / T) * inner ℝ h0 (w t)) (Ioo 0 T) :=
      (int_inner_fn (memLp_smul_const pφ.continuousOn h0) hw2).congr
        (Eventually.of_forall fun t => by simp [inner_smul_left])
    have hsum : (∫ t in Ioo 0 T, (-1 / T) * inner ℝ h0 (U t)) +
        ∫ t in Ioo 0 T, (1 - t / T) * inner ℝ h0 (w t) = -(1 * inner ℝ h0 c1) := by
      rw [ioo_eq_interval hT.le, ioo_eq_interval hT.le, ← intervalIntegral.integral_add iX
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 iY)]
      simpa using ib
    rw [e] at l
    simp only [zero_div, sub_zero, one_mul] at l hsum
    linarith
  have hc2h : c2 = jE ι h := by
    have hj : ∀ j, c2 (d j) = jE ι h (d j) := by
      intro j
      have l := lim_b ι hT hFH hf (X := fun k => x (ψ k)) (Y := fun k => y (ψ k))
        (Zs := fun k => z (ψ k)) (fun k => hyz _) hy0' hhψ (d j) (hgalv j) (fun k => hxL _)
        (fun k => hyL _) hu2 hw2 hcX hcY pφ hφ'c hφT
      have ib := ibp_scalar hT.le (pW.clm (ContinuousLinearMap.apply ℝ ℝ (d j))) pφ
      simp only [ContinuousLinearMap.apply_apply, hφT, zero_mul, zero_sub, hW0] at ib
      have e : ∫ t in Ioo 0 T, (-1 / T) * inner ℝ (ι (d j)) (w t) =
          ∫ t in Ioo 0 T, (-1 / T) * W t (d j) := by
        refine integral_congr_ae ?_
        filter_upwards [hc2'] with t ht
        have : W t = jE ι (w t) := by simp only [hW]; rw [← ht]; rfl
        rw [this, jE_apply, real_inner_comm]
      have cW : ContinuousOn (fun t => W t (d j)) (Icc 0 T) :=
        (ContinuousLinearMap.apply ℝ ℝ (d j)).continuous.comp_continuousOn pW.continuousOn
      have iX : IntervalIntegrable (fun t => (-1 / T) * W t (d j)) volume 0 T :=
        ((continuousOn_const.mul cW).mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
      have iY : IntegrableOn (fun t => (1 - t / T) * utt t (d j)) (Ioo 0 T) := by
        have := ((ContinuousLinearMap.apply ℝ ℝ (d j)).integrable_comp huttI)
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn pφ.continuousOn
        refine (this.bdd_mul (f := fun t => 1 - t / T) (c := C) ?_ ?_).congr (Eventually.of_forall fun t => by simp)
        · exact (pφ.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hC t (Ioo_subset_Icc_self ht)
      have hsum : (∫ t in Ioo 0 T, (-1 / T) * W t (d j)) +
          ∫ t in Ioo 0 T, (1 - t / T) * utt t (d j) = -(1 * c2 (d j)) := by
        rw [ioo_eq_interval hT.le, ioo_eq_interval hT.le, ← intervalIntegral.integral_add iX
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 iY)]
        simpa using ib
      have e2 : ∀ t, utt t (d j) = inner ℝ (f t) (ι (d j)) - A t (u t) (d j) := by
        intro t; simp [hutt, jE_apply]
      simp only [e2] at hsum
      rw [e] at l
      simp only [zero_div, sub_zero, one_mul] at l hsum
      rw [jE_apply, real_inner_comm]
      linarith
    have := hd.equalizer c2.continuous (jE ι h).continuous (funext hj)
    exact DFunLike.coe_injective this
  refine ⟨u, w, utt, hu2, hw2, huttL, hd1, hd2, Eventually.of_forall fun t v => hutteq t v,
    ⟨U, pU.continuousOn, hc1'.mono fun t ht => ht.symm, by rw [hU0, hc1g]⟩,
    ⟨W, pW.continuousOn, hc2'.mono fun t ht => ?_, by rw [hW0, hc2h]; rfl⟩⟩
  simp only [hW]; rw [← ht]

end galE

end HypW


open HunterPDE.Hyperbolic MeasureTheory Set in
theorem solution {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : V →L[ℝ] H) (hι : Function.Injective ι) (hdense : DenseRange ι)
    (T : ℝ) (hT : 0 < T) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M θ lam : ℝ) (hθ : 0 < θ)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (f : ℝ → H) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (g : V) (h : H) :
    ∃ (u : ℝ → V) (u_t : ℝ → H) (u_tt : ℝ → StrongDual ℝ V),
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧ MemLp u_t 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp u_tt 2 (volume.restrict (Ioo 0 T)) ∧
      HasWeakTimeDeriv T (fun t => ι (u t)) u_t ∧
      HasWeakTimeDeriv T (fun t => (innerSL ℝ (u_t t)).comp ι) u_tt ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : V,
        u_tt t v + A t (u t) v = inner ℝ (f t) (ι v)) ∧
      (∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), U t = ι (u t)) ∧ U 0 = ι g) ∧
      (∃ W : ℝ → StrongDual ℝ V, ContinuousOn W (Icc 0 T) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), W t = (innerSL ℝ (u_t t)).comp ι) ∧
        W 0 = (innerSL ℝ h).comp ι) :=
  HypW.gal_main ι hι hdense T hT A A' M θ lam hθ hAM hA'M hsymm hcoer hmeas hftc f hf g h
