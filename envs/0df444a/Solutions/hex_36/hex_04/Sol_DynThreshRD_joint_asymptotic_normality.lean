-- Prove2me | solution 1 for DynThreshRD.joint_asymptotic_normality
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:29:22.489512+00:00
-- url     : https://prove2.me/submissions/64af027b-8314-4488-b96b-fef81ee4c046

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
def phi (x : ℝ) : ℝ := Real.smoothTransition (x - 1) * Real.smoothTransition (2 - x)
def pdfY0 (y : ℝ) : ℝ := if 1 ≤ |y| then (5 / 4) * |y| ^ (-(7 : ℝ) / 2) else 0
def nuY0 : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (pdfY0 y))
def sgn (y : ℝ) : ℝ := if 1 ≤ y then 1 else if y ≤ -1 then -1 else 0
def epsY (y : ℝ) : ℝ := |y| ^ (-(1 : ℝ) / 8) / 12
def qY (y : ℝ) : ℝ := if 1 ≤ y then y ^ ((9 : ℝ) / 8) else 0
def f1 (y z : ℝ) : ℝ :=
  (if |z| ≤ 3 then 1 / 12 else 0) + sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2)))
def y0of (s : PHist 1) : ℝ := (s 0).2.2
lemma measurable_y0of : Measurable y0of :=
  measurable_snd.comp (measurable_snd.comp (measurable_pi_apply 0))
lemma measurable_qY : Measurable qY := by
  unfold qY; exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
def kZ1y : Kernel ℝ EReal :=
  (Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
      (fun y z => ENNReal.ofReal (f1 y z))).map (fun x : ℝ => (x : EReal)) +
    Kernel.const ℝ ((1 / 2 : ℝ≥0∞) • Measure.dirac (⊥ : EReal))
def kZ0 : (t : ℕ) → Kernel (PHist t) EReal
  | 0 => Kernel.const _ (Measure.dirac ⊥)
  | 1 => kZ1y.comap y0of measurable_y0of
  | (_ + 2) => Kernel.const _ (Measure.dirac ⊥)
def kY0 : (t : ℕ) → Kernel (PHist t × EReal × Bool) ℝ
  | 0 => Kernel.const _ nuY0
  | 1 => Kernel.deterministic (fun p => qY (y0of p.1))
      (measurable_qY.comp (measurable_y0of.comp measurable_fst))
  | (_ + 2) => Kernel.const _ (Measure.dirac 0)
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
namespace BO
lemma phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma phi_le_one (x : ℝ) : phi x ≤ 1 := by
  unfold phi
  have h1 := Real.smoothTransition.le_one (x - 1)
  have h2 := Real.smoothTransition.le_one (2 - x)
  have h3 := Real.smoothTransition.nonneg (x - 1)
  have h4 := Real.smoothTransition.nonneg (2 - x)
  nlinarith
lemma phi_of_le_one {x : ℝ} (hx : x ≤ 1) : phi x = 0 := by
  unfold phi; rw [Real.smoothTransition.zero_of_nonpos (x := x - 1) (by linarith), zero_mul]
lemma phi_of_two_le {x : ℝ} (hx : 2 ≤ x) : phi x = 0 := by
  unfold phi; rw [Real.smoothTransition.zero_of_nonpos (x := 2 - x) (by linarith), mul_zero]
lemma phi_contDiff {n : ℕ∞} : ContDiff ℝ n phi := by
  unfold phi
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
lemma phi_continuous : Continuous phi := (phi_contDiff (n := 0)).continuous
lemma sgn_eq_zero {y : ℝ} (hy : |y| < 1) : sgn y = 0 := by
  unfold sgn
  rw [abs_lt] at hy
  rw [if_neg (by linarith), if_neg (by linarith)]
lemma abs_sgn_le (y : ℝ) : |sgn y| ≤ 1 := by
  unfold sgn; split_ifs <;> simp
lemma epsY_nonneg (y : ℝ) : 0 ≤ epsY y := by
  unfold epsY; positivity
lemma epsY_le {y : ℝ} (hy : 1 ≤ |y|) : epsY y ≤ 1 / 12 := by
  unfold epsY
  have : |y| ^ (-(1 : ℝ) / 8) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  linarith
lemma bump_term_zero_of_abs_gt {y z : ℝ} (hy : 1 ≤ |y|) (hz : 3 < |z|) :
    phi (|y| * z) - phi (|y| * (z - 1 / 2)) = 0 := by
  rcases lt_abs.mp hz with hz | hz
  · rw [phi_of_two_le (by nlinarith), phi_of_two_le (by nlinarith)]; simp
  · rw [phi_of_le_one (by nlinarith), phi_of_le_one (by nlinarith)]; simp
lemma f1_nonneg (y z : ℝ) : 0 ≤ f1 y z := by
  unfold f1
  by_cases hy : 1 ≤ |y|
  · by_cases hz : |z| ≤ 3
    · rw [if_pos hz]
      have hs := abs_sgn_le y
      have he := epsY_le hy
      have he0 := epsY_nonneg y
      have hd : |phi (|y| * z) - phi (|y| * (z - 1 / 2))| ≤ 1 := by
        rw [abs_le]
        have := phi_nonneg (|y| * z); have := phi_le_one (|y| * z)
        have := phi_nonneg (|y| * (z - 1 / 2)); have := phi_le_one (|y| * (z - 1 / 2))
        constructor <;> linarith
      have : |sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2)))| ≤ 1 / 12 := by
        rw [abs_mul, abs_mul, abs_of_nonneg he0]
        calc |sgn y| * epsY y * |phi (|y| * z) - phi (|y| * (z - 1 / 2))|
            ≤ 1 * (1 / 12) * 1 := by gcongr
          _ = 1 / 12 := by norm_num
      have := neg_abs_le (sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2))))
      linarith
    · rw [if_neg hz, bump_term_zero_of_abs_gt hy (lt_of_not_ge hz)]; simp
  · rw [sgn_eq_zero (lt_of_not_ge hy)]
    split_ifs <;> norm_num
lemma measurable_sgn : Measurable sgn := by
  unfold sgn
  exact Measurable.ite measurableSet_Ici measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
lemma measurable_epsY : Measurable epsY := by
  unfold epsY; fun_prop
lemma measurable_f1 : Measurable (Function.uncurry f1) := by
  have hb : Measurable (fun p : ℝ × ℝ => if |p.2| ≤ 3 then (1 / 12 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const
  have hp : Continuous phi := phi_continuous
  have h1 : Measurable (fun p : ℝ × ℝ => phi (|p.1| * p.2)) := by
    exact (hp.comp (by fun_prop)).measurable
  have h2 : Measurable (fun p : ℝ × ℝ => phi (|p.1| * (p.2 - 1 / 2))) := by
    exact (hp.comp (by fun_prop)).measurable
  have := hb.add (((measurable_sgn.comp measurable_fst).mul
    (measurable_epsY.comp measurable_fst)).mul (h1.sub h2))
  exact this
lemma measurable_f1_ennreal :
    Measurable (Function.uncurry fun y z => ENNReal.ofReal (f1 y z)) :=
  ENNReal.measurable_ofReal.comp measurable_f1
lemma integrable_bump {a : ℝ} (ha : 1 ≤ a) : Integrable (fun z : ℝ => phi (a * z)) := by
  apply Continuous.integrable_of_hasCompactSupport (phi_continuous.comp (by fun_prop))
  apply HasCompactSupport.intro (K := Icc (-2) 2) isCompact_Icc
  intro x hx
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact phi_of_le_one (by nlinarith)
  · exact phi_of_two_le (by nlinarith)
lemma base_eq (z : ℝ) : (if |z| ≤ 3 then (1 / 12 : ℝ) else 0) =
    (Icc (-3 : ℝ) 3).indicator (fun _ => (1 / 12 : ℝ)) z := by
  simp only [indicator, mem_Icc, abs_le]
lemma integrable_base : Integrable (fun z : ℝ => if |z| ≤ 3 then (1 / 12 : ℝ) else 0) := by
  simp_rw [base_eq]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
lemma integral_base : ∫ z : ℝ, (if |z| ≤ 3 then (1 / 12 : ℝ) else 0) = 1 / 2 := by
  simp_rw [base_eq]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
  norm_num
lemma integrable_f1 (y : ℝ) : Integrable (f1 y) := by
  by_cases hy : 1 ≤ |y|
  · unfold f1
    exact integrable_base.add (((integrable_bump hy).sub
      ((integrable_bump hy).comp_sub_right (1 / 2))).const_mul _)
  · have : f1 y = fun z => if |z| ≤ 3 then (1 / 12 : ℝ) else 0 := by
      funext z; unfold f1; rw [sgn_eq_zero (lt_of_not_ge hy)]; ring
    rw [this]; exact integrable_base
lemma integral_f1 (y : ℝ) : ∫ z, f1 y z = 1 / 2 := by
  by_cases hy : 1 ≤ |y|
  · unfold f1
    have h1 : Integrable (fun z : ℝ => phi (|y| * z)) := integrable_bump hy
    have h2 : Integrable (fun z : ℝ => phi (|y| * (z - 1 / 2))) :=
      (integrable_bump hy).comp_sub_right (1 / 2)
    have h12 : Integrable (fun z : ℝ => phi (|y| * z) - phi (|y| * (z - 1 / 2))) := h1.sub h2
    have hg : Integrable (fun z : ℝ =>
        sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2)))) := h12.const_mul _
    rw [integral_add integrable_base hg, integral_base, integral_const_mul,
      integral_sub h1 h2]
    rw [integral_sub_right_eq_self (fun z => phi (|y| * z)) (1 / 2 : ℝ)]
    ring
  · have : f1 y = fun z => if |z| ≤ 3 then (1 / 12 : ℝ) else 0 := by
      funext z; unfold f1; rw [sgn_eq_zero (lt_of_not_ge hy)]; ring
    rw [this]; exact integral_base
lemma lintegral_f1 (y : ℝ) : ∫⁻ z, ENNReal.ofReal (f1 y z) = 1 / 2 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_f1 y)
    (Eventually.of_forall (f1_nonneg y)), integral_f1]
  rw [ENNReal.ofReal_div_of_pos two_pos]; simp
instance kZ1y_markov : IsMarkovKernel kZ1y := by
  refine ⟨fun y => ⟨?_⟩⟩
  unfold kZ1y
  rw [add_apply, Kernel.map_apply _ measurable_coe_real_ereal, Kernel.const_apply,
    Measure.add_apply, Measure.map_apply measurable_coe_real_ereal MeasurableSet.univ,
    Kernel.withDensity_apply' _ measurable_f1_ennreal]
  simp only [preimage_univ, Measure.restrict_univ, Kernel.const_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [lintegral_f1]; exact ENNReal.add_halves 1
def hp (x : ℝ) : ℝ := (Ici (1 : ℝ)).indicator (fun x => x ^ (-(7 : ℝ) / 2)) x
lemma integrable_hp : Integrable hp := by
  unfold hp
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
lemma integral_hp : ∫ x, hp x = 2 / 5 := by
  unfold hp
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num
lemma pdfY0_eq (y : ℝ) : pdfY0 y = 5 / 4 * (hp y + hp (-y)) := by
  unfold pdfY0 hp indicator
  simp only [mem_Ici]
  by_cases h1 : 1 ≤ y
  · rw [if_pos (by rw [abs_of_nonneg (by linarith)]; exact h1), if_pos h1, if_neg (by linarith),
      abs_of_nonneg (by linarith)]; ring
  · by_cases h2 : y ≤ -1
    · rw [if_pos (by rw [abs_of_neg (by linarith)]; linarith), if_neg h1, if_pos (by linarith),
        abs_of_neg (by linarith)]; ring
    · rw [if_neg (not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)),
        if_neg h1, if_neg (by linarith)]; ring
lemma pdfY0_nonneg (y : ℝ) : 0 ≤ pdfY0 y := by
  unfold pdfY0; split_ifs <;> positivity
lemma integrable_pdfY0 : Integrable pdfY0 := by
  have : pdfY0 = fun y => 5 / 4 * (hp y + hp (-y)) := funext pdfY0_eq
  rw [this]; exact (integrable_hp.add integrable_hp.comp_neg).const_mul _
lemma integral_pdfY0 : ∫ y, pdfY0 y = 1 := by
  have : pdfY0 = fun y => 5 / 4 * (hp y + hp (-y)) := funext pdfY0_eq
  rw [this, integral_const_mul, integral_add integrable_hp integrable_hp.comp_neg,
    integral_neg_eq_self, integral_hp]
  norm_num
theorem nuY0_prob : IsProbabilityMeasure nuY0 := by
  refine ⟨?_⟩
  unfold nuY0
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_pdfY0
      (Eventually.of_forall pdfY0_nonneg), integral_pdfY0, ENNReal.ofReal_one]
theorem kZ0_markov : ∀ t, IsMarkovKernel (kZ0 t) := by
  intro t
  rcases t with _ | _ | t
  · show IsMarkovKernel (Kernel.const _ (Measure.dirac ⊥)); infer_instance
  · show IsMarkovKernel (kZ1y.comap y0of measurable_y0of); infer_instance
  · show IsMarkovKernel (Kernel.const _ (Measure.dirac ⊥)); infer_instance
theorem kY0_markov : ∀ t, IsMarkovKernel (kY0 t) := by
  intro t
  rcases t with _ | _ | t
  · have := nuY0_prob
    show IsMarkovKernel (Kernel.const _ nuY0); infer_instance
  · show IsMarkovKernel (Kernel.deterministic (fun p : PHist 1 × EReal × Bool => qY (y0of p.1))
      (measurable_qY.comp (measurable_y0of.comp measurable_fst))); infer_instance
  · show IsMarkovKernel (Kernel.const _ (Measure.dirac 0)); infer_instance
theorem kZ0_noTop : ∀ t s, kZ0 t s {⊤} = 0 := by
  intro t
  rcases t with _ | _ | t
  · intro s; show (Kernel.const _ (Measure.dirac (⊥ : EReal))) s {⊤} = 0
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  · intro s
    show (kZ1y.comap y0of measurable_y0of) s {⊤} = 0
    rw [Kernel.comap_apply]
    unfold kZ1y
    rw [add_apply, Kernel.map_apply _ measurable_coe_real_ereal, Kernel.const_apply,
      Measure.add_apply, Measure.map_apply measurable_coe_real_ereal (measurableSet_singleton _)]
    have : ((fun x : ℝ => (x : EReal)) ⁻¹' {⊤}) = ∅ := by
      ext x; simp
    rw [this, measure_empty, zero_add, Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  · intro s; show (Kernel.const _ (Measure.dirac (⊥ : EReal))) s {⊤} = 0
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
end BO
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
theorem kZ0_markov : type_of% @BO.kZ0_markov := @BO.kZ0_markov
theorem kY0_markov : type_of% @BO.kY0_markov := @BO.kY0_markov
theorem kZ0_noTop : type_of% @BO.kZ0_noTop := @BO.kZ0_noTop
def M0 : Model where
  kZ := kZ0
  kY := kY0
  markovZ := kZ0_markov
  markovY := kY0_markov
  noTop := kZ0_noTop
def f0 : (t : ℕ) → PHist t → ℝ → ℝ
  | 0 => fun _ _ => 0
  | 1 => fun s z => f1 (y0of s) z
  | (_ + 2) => fun _ _ => 0
def K0 (u : ℝ) : ℝ := max 0 (1 - |u|)
def h0 (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 : ℝ) / 5)
def Tn0 (_ : ℕ) : ℕ := 1
def qbar : ℝ := ∫ y, qY y ∂nuY0
def Iphi : ℝ := ∫ x in (1 : ℝ)..2, x ^ (-(5 : ℝ) / 2) * phi x
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
namespace A
variable {κ : (n : ℕ) → Kernel (Iic n → Obs) Obs} [∀ n, IsMarkovKernel (κ n)]
lemma lintegral_traj_succ (a : ℕ) (x : Iic a → Obs) {F : (ℕ → Obs) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(Kernel.traj (X := fun _ => Obs) κ a x) =
      ∫⁻ y, ∫⁻ ω, F ω ∂(Kernel.traj (X := fun _ => Obs) κ (a + 1)
        (IicProdIoc (X := fun _ => Obs) a (a + 1) (x, MeasurableEquiv.piSingleton (X := fun _ => Obs) a y))) ∂(κ a x) := by
  have hI : Measurable (IicProdIoc (X := fun _ => Obs) a (a + 1)) := measurable_IicProdIoc
  have hg : Measurable (fun p => ∫⁻ b, F b ∂(Kernel.traj (X := fun _ => Obs) κ (a + 1)
      (IicProdIoc (X := fun _ => Obs) a (a + 1) p))) := (hF.lintegral_kernel).comp hI
  rw [← Kernel.traj_comp_partialTraj (Nat.le_add_right a 1), Kernel.lintegral_comp _ _ _ hF,
    Kernel.partialTraj_succ_self, Kernel.map_apply _ hI,
    lintegral_map (hF.lintegral_kernel) hI, Kernel.lintegral_id_prod hg,
    Kernel.map_apply _ (MeasurableEquiv.measurable _),
    lintegral_map _ (MeasurableEquiv.measurable _)]
  exact hg.comp measurable_prodMk_left
lemma lintegral_traj_two (x : Iic 2 → Obs) (G : Obs → Obs → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) :
    ∫⁻ ω, G (ω 1) (ω 2) ∂(Kernel.traj (X := fun _ => Obs) κ 2 x) =
      G (x ⟨1, by simp⟩) (x ⟨2, by simp⟩) := by
  have hm : Measurable (fun ω : ℕ → Obs => G (ω 1) (ω 2)) :=
    hG.comp (f := fun ω : ℕ → Obs => (ω 1, ω 2)) ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  rw [Kernel.lintegral_traj x hm]
  simp [Function.updateFinset]
lemma measurable_phi : Measurable phi := by
  unfold phi
  exact (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).measurable.mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)).measurable
lemma measurable_sgn : Measurable sgn := by
  unfold sgn
  exact Measurable.ite measurableSet_Ici measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
lemma measurable_f1 : Measurable (Function.uncurry f1) := by
  unfold f1
  apply Measurable.add
  · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const
  · have hp := measurable_phi
    have hs := measurable_sgn
    unfold epsY
    fun_prop
instance kZ1y_markov : IsMarkovKernel kZ1y := by
  refine ⟨fun y => ⟨?_⟩⟩
  have h := (kZ0_markov 1).isProbabilityMeasure (fun _ => ((⊥ : EReal), false, y))
  have : kZ0 1 (fun _ => ((⊥ : EReal), false, y)) = kZ1y y := rfl
  rw [this] at h
  exact h.measure_univ
example (s : PHist 1) : M0.kZ 1 s = kZ1y (y0of s) := rfl
example (s : PHist 1) (z : EReal) (a : Bool) : M0.kY 1 (s, z, a) = Measure.dirac (qY (y0of s)) := by
  rfl
example (p : PHist 0 × EReal × Bool) : M0.kY 0 p = nuY0 := rfl
example (s : PHist 0) : M0.kZ 0 s = Measure.dirac ⊥ := rfl
lemma lintegral_stepKernel (M : Model) (c : ℝ) (t : ℕ) (s : PHist t) (g : Obs → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ o, g o ∂(stepKernel M c t s) =
      ∫⁻ z, ∫⁻ y, g (z, thr c z, y) ∂(M.kY t (s, z, thr c z)) ∂(M.kZ t s) := by
  unfold stepKernel
  rw [Kernel.map_apply _ (measurable_obsOf c), lintegral_map hg (measurable_obsOf c),
    Kernel.lintegral_compProd _ _ _ (f := fun p : EReal × ℝ => g (p.1, thr c p.1, p.2))
      (hg.comp (measurable_obsOf c))]
  rfl
lemma lintegral_kZ1y (y : ℝ) (g : EReal → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(kZ1y y) = (∫⁻ x : ℝ, ENNReal.ofReal (f1 y x) * g (x : EReal)) +
      (1 / 2 : ℝ≥0∞) * g ⊥ := by
  unfold kZ1y
  rw [FunLike.coe_add, Pi.add_apply, lintegral_add_measure, Kernel.map_apply _ (by fun_prop),
    lintegral_map hg (by fun_prop), Kernel.withDensity_apply _ (measurable_f1.ennreal_ofReal),
    Kernel.const_apply, Kernel.const_apply, lintegral_smul_measure, lintegral_dirac]
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (f1 y z)) :=
    (measurable_f1.comp (measurable_prodMk_left (x := y))).ennreal_ofReal
  have := lintegral_withDensity_eq_lintegral_mul (volume : Measure ℝ) hm
    (hg.comp measurable_coe_real_ereal)
  simp only [Function.comp_def] at this
  rw [this, smul_eq_mul]
  rfl
lemma phi_eq_zero_of_le_one {x : ℝ} (h : x ≤ 1) : phi x = 0 := by
  unfold phi; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
lemma phi_eq_zero_of_two_le {x : ℝ} (h : 2 ≤ x) : phi x = 0 := by
  unfold phi; rw [Real.smoothTransition.zero_of_nonpos (x := 2 - x) (by linarith), mul_zero]
lemma phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma phi_le_one (x : ℝ) : phi x ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)
lemma continuous_phi : Continuous phi := by
  unfold phi
  exact (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))
lemma integrable_phi : Integrable phi := by
  refine continuous_phi.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := (1:ℝ)) (b := 2)) ?_)
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · exact phi_eq_zero_of_le_one h.le
  · exact phi_eq_zero_of_two_le h.le
lemma integrable_u (y : ℝ) : Integrable (fun x => phi (|y| * x)) := by
  by_cases hy : y = 0
  · subst hy
    simp only [abs_zero, zero_mul, phi_eq_zero_of_le_one zero_le_one]
    exact integrable_zero _ _ _
  · exact integrable_phi.comp_mul_left' (abs_ne_zero.2 hy)
lemma sgn_eq_zero {y : ℝ} (h : ¬ 1 ≤ |y|) : sgn y = 0 := by
  rw [not_le, abs_lt] at h
  unfold sgn
  rw [if_neg (by linarith), if_neg (by linarith)]
lemma f1_nonneg (y x : ℝ) : 0 ≤ f1 y x := by
  unfold f1
  by_cases hy : 1 ≤ |y|
  · have hb : |sgn y * epsY y * (phi (|y| * x) - phi (|y| * (x - 1 / 2)))| ≤ 1 / 12 := by
      have h1 : |sgn y| ≤ 1 := by
        unfold sgn; split_ifs <;> simp
      have h2 : 0 ≤ epsY y := by unfold epsY; positivity
      have h2' : epsY y ≤ 1 / 12 := by
        unfold epsY
        have := Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num : (-(1 : ℝ) / 8) ≤ 0)
        linarith
      have h3 : |phi (|y| * x) - phi (|y| * (x - 1 / 2))| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [phi_nonneg (|y| * x), phi_le_one (|y| * x),
          phi_nonneg (|y| * (x - 1 / 2)), phi_le_one (|y| * (x - 1 / 2))]
      rw [abs_mul, abs_mul, abs_of_nonneg h2]
      calc |sgn y| * epsY y * |phi (|y| * x) - phi (|y| * (x - 1 / 2))|
          ≤ 1 * (1 / 12) * 1 := by gcongr
        _ = 1 / 12 := by norm_num
    by_cases hx : |x| ≤ 3
    · rw [if_pos hx]
      linarith [neg_abs_le (sgn y * epsY y * (phi (|y| * x) - phi (|y| * (x - 1 / 2))))]
    · rw [if_neg hx]
      rw [not_le, lt_abs] at hx
      have hy0 : (0 : ℝ) < |y| := by linarith
      rcases hx with hx | hx
      · rw [phi_eq_zero_of_two_le (by nlinarith), phi_eq_zero_of_two_le (by nlinarith)]
        simp
      · rw [phi_eq_zero_of_le_one (by nlinarith), phi_eq_zero_of_le_one (by nlinarith)]
        simp
  · rw [sgn_eq_zero hy]
    simp only [zero_mul, add_zero]
    split_ifs <;> norm_num
lemma base_eq : (fun x : ℝ => if |x| ≤ 3 then (1 / 12 : ℝ) else 0) =
    (Set.Icc (-3) 3).indicator (fun _ => (1 / 12 : ℝ)) := by
  funext x
  simp [Set.indicator, abs_le]
lemma integrable_base : Integrable (fun x : ℝ => if |x| ≤ 3 then (1 / 12 : ℝ) else 0) := by
  rw [base_eq]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp) (by simp))
lemma integrable_bump (y : ℝ) :
    Integrable (fun x => sgn y * epsY y * (phi (|y| * x) - phi (|y| * (x - 1 / 2)))) := by
  refine Integrable.const_mul ?_ _
  refine (integrable_u y).sub ?_
  have := (integrable_u y).comp_sub_right (1 / 2)
  simpa [mul_sub] using this
lemma integrable_f1 (y : ℝ) : Integrable (f1 y) := by
  have : f1 y = fun x => (if |x| ≤ 3 then (1 / 12 : ℝ) else 0) +
      sgn y * epsY y * (phi (|y| * x) - phi (|y| * (x - 1 / 2))) := rfl
  rw [this]
  exact integrable_base.add (integrable_bump y)
lemma setIntegral_f1 (y : ℝ) : ∫ x in Set.Ici 0, f1 y x = 1 / 4 := by
  have : f1 y = fun x => (if |x| ≤ 3 then (1 / 12 : ℝ) else 0) +
      sgn y * epsY y * (phi (|y| * x) - phi (|y| * (x - 1 / 2))) := rfl
  rw [this, integral_add integrable_base.integrableOn (integrable_bump y).integrableOn]
  have hbase : ∫ x in Set.Ici (0 : ℝ), (if |x| ≤ 3 then (1 / 12 : ℝ) else 0) = 1 / 4 := by
    rw [base_eq, setIntegral_indicator measurableSet_Icc]
    have : Set.Ici (0 : ℝ) ∩ Set.Icc (-3) 3 = Set.Icc 0 3 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [this, setIntegral_const]
    simp; norm_num
  have hbump : ∫ x in Set.Ici (0 : ℝ), sgn y * epsY y * (phi (|y| * x) - phi (|y| * (x - 1 / 2)))
      = 0 := by
    rw [integral_const_mul]
    by_cases hc : sgn y * epsY y = 0
    · rw [hc, zero_mul]
    have hy : y ≠ 0 := by
      rintro rfl; apply hc; norm_num [sgn]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have hu := integrable_u y
      have hu2 : Integrable (fun x => phi (|y| * (x - 1 / 2))) :=
        (integrable_u y).comp_sub_right (1 / 2)
      rw [integral_sub hu hu2]
      have : ∫ x, phi (|y| * (x - 1 / 2)) = ∫ x, phi (|y| * x) :=
        integral_sub_right_eq_self (fun x => phi (|y| * x)) (1 / 2)
      rw [this, sub_self, mul_zero]
    · intro x hx
      simp only [Set.mem_Ici, not_le] at hx
      have h0 : 0 ≤ |y| := abs_nonneg y
      rw [phi_eq_zero_of_le_one (by nlinarith), phi_eq_zero_of_le_one (by nlinarith), sub_self]
  rw [hbase, hbump, add_zero]
section Traj
variable {κ : (n : ℕ) → Kernel (Iic n → Obs) Obs} [∀ n, IsMarkovKernel (κ n)]
lemma lintegral_traj_coord (a : ℕ) (x : Iic a → Obs) (i : ℕ) (hi : i ≤ a) (G : Obs → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ ω, G (ω i) ∂(Kernel.traj (X := fun _ => Obs) κ a x) = G (x ⟨i, Finset.mem_Iic.2 hi⟩) := by
  rw [Kernel.lintegral_traj (f := fun ω : ℕ → Obs => G (ω i)) x (hG.comp (measurable_pi_apply i))]
  simp [Function.updateFinset, hi]
lemma lintegral_traj_one_two (x : Iic 1 → Obs) (G : Obs → Obs → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) :
    ∫⁻ ω, G (ω 1) (ω 2) ∂(Kernel.traj (X := fun _ => Obs) κ 1 x) =
      ∫⁻ o, G (x ⟨1, by simp⟩) o ∂(κ 1 x) := by
  have hm : Measurable (fun ω : ℕ → Obs => G (ω 1) (ω 2)) :=
    hG.comp (f := fun ω : ℕ → Obs => (ω 1, ω 2)) ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  rw [lintegral_traj_succ 1 x hm]
  refine lintegral_congr fun o => ?_
  rw [lintegral_traj_two _ G hG]
  simp [IicProdIoc, MeasurableEquiv.piSingleton]
lemma lintegral_traj_zero_two (x : Iic 0 → Obs) (G : Obs → Obs → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) :
    ∫⁻ ω, G (ω 1) (ω 2) ∂(Kernel.traj (X := fun _ => Obs) κ 0 x) =
      ∫⁻ o1, ∫⁻ o2, G o1 o2 ∂(κ 1 (IicProdIoc (X := fun _ => Obs) 0 1
        (x, MeasurableEquiv.piSingleton (X := fun _ => Obs) 0 o1))) ∂(κ 0 x) := by
  have hm : Measurable (fun ω : ℕ → Obs => G (ω 1) (ω 2)) :=
    hG.comp (f := fun ω : ℕ → Obs => (ω 1, ω 2)) ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  rw [lintegral_traj_succ 0 x hm]
  refine lintegral_congr fun o => ?_
  rw [lintegral_traj_one_two _ G hG]
  simp [IicProdIoc, MeasurableEquiv.piSingleton]
end Traj
lemma measurable_liftHist (t : ℕ) : Measurable (liftHist t) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : (i : ℕ) = 0
  · simp only [liftHist, h, dif_pos]; exact measurable_const
  · simp only [liftHist, h, dif_neg, not_false_eq_true]; exact measurable_pi_apply _
lemma measurable_snoc_y {t : ℕ} (s : PHist t) (z : EReal) (a : Bool) :
    Measurable (fun y : ℝ => (Fin.snoc s ((z, a, y) : Obs) : PHist (t + 1))) := by
  refine measurable_pi_lambda _ fun j => ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]; exact measurable_const
  · simp only [Fin.snoc_last]; fun_prop
lemma law_eq (M : Model) (c : ℝ) :
    law M c = Kernel.traj (X := fun _ => Obs) (trajKernel M c) 0
      ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm default) := by
  unfold law Kernel.trajMeasure
  have h1 : (Measure.dirac (default : Obs)).map ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm)
      = Measure.dirac ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm default) :=
    Measure.map_dirac' (MeasurableEquiv.measurable _) _
  show Measure.bind ((Measure.dirac (default : Obs)).map ((MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm)) (Kernel.traj (X := fun _ => Obs) (trajKernel M c) 0) = _
  rw [h1]
  exact Measure.dirac_bind (Kernel.measurable _) _
lemma lintegral_trajKernel0 (x : Iic 0 → Obs) (g : Obs → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ o, g o ∂(trajKernel M0 0 0 x) = ∫⁻ y, g (⊥, false, y) ∂nuY0 := by
  change ∫⁻ o, g o ∂(stepKernel M0 0 0 (dropDummy 0 x)) = _
  rw [lintegral_stepKernel _ _ _ _ g hg]
  change ∫⁻ z, ∫⁻ y, g (z, thr 0 z, y) ∂nuY0 ∂(Measure.dirac ⊥) = _
  rw [lintegral_dirac]
  simp [thr]
lemma lintegral_trajKernel1 (x : Iic 1 → Obs) (g : Obs → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ o, g o ∂(trajKernel M0 0 1 x) =
      ∫⁻ z, g (z, thr 0 z, qY (y0of (dropDummy 1 x))) ∂(kZ1y (y0of (dropDummy 1 x))) := by
  change ∫⁻ o, g o ∂(stepKernel M0 0 1 (dropDummy 1 x)) = _
  rw [lintegral_stepKernel _ _ _ _ g hg]
  refine lintegral_congr fun z => ?_
  change ∫⁻ y, g (z, thr 0 z, y) ∂(Kernel.deterministic (fun p : PHist 1 × EReal × Bool => qY (y0of p.1))
    (measurable_qY.comp (measurable_y0of.comp measurable_fst)) (dropDummy 1 x, z, thr 0 z)) = _
  rw [Kernel.deterministic_apply, lintegral_dirac]
lemma law_two (G : Obs → Obs → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    ∫⁻ ω, G (ω 1) (ω 2) ∂(law M0 0) =
      ∫⁻ y, ∫⁻ z, G (⊥, false, y) (z, thr 0 z, qY y) ∂(kZ1y y) ∂nuY0 := by
  rw [law_eq, lintegral_traj_zero_two _ G hG]
  set x0 := (MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm default
  have hf : Measurable (fun o1 : Obs => IicProdIoc (X := fun _ => Obs) 0 1
      (x0, MeasurableEquiv.piSingleton (X := fun _ => Obs) 0 o1)) :=
    measurable_IicProdIoc.comp (measurable_const.prodMk (MeasurableEquiv.measurable _))
  have hmeas : Measurable (fun o1 : Obs => ∫⁻ o2, G o1 o2 ∂(trajKernel M0 0 1
      (IicProdIoc (X := fun _ => Obs) 0 1 (x0, MeasurableEquiv.piSingleton (X := fun _ => Obs) 0 o1)))) :=
    Measurable.lintegral_kernel_prod_right (κ := (trajKernel M0 0 1).comap _ hf) hG
  rw [lintegral_trajKernel0 _ _ hmeas]
  refine lintegral_congr fun y => ?_
  have hGl : ∀ o, Measurable (G o) := fun o => hG.comp measurable_prodMk_left
  rw [lintegral_trajKernel1 _ _ (hGl _)]
  rfl
lemma forced0_eq (s : PHist 0) (z : EReal) (a : Bool) :
    forcedLaw M0 0 0 s z a = nuY0.bind (fun y => Kernel.traj (X := fun _ => Obs) (trajKernel M0 0) 1
      (liftHist 1 (Fin.snoc s ((z, a, y) : Obs)))) := rfl
lemma measurable_forced_fun {t : ℕ} (s : PHist t) (z : EReal) (a : Bool) :
    Measurable (fun y => Kernel.traj (X := fun _ => Obs) (trajKernel M0 0) (t + 1)
      (liftHist (t + 1) (Fin.snoc s ((z, a, y) : Obs)))) :=
  (Kernel.measurable _).comp ((measurable_liftHist _).comp (measurable_snoc_y s z a))
lemma forced0_two (s : PHist 0) (z : EReal) (a : Bool) (G : Obs → Obs → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) :
    ∫⁻ ω, G (ω 1) (ω 2) ∂(forcedLaw M0 0 0 s z a) =
      ∫⁻ y, ∫⁻ z', G (z, a, y) (z', thr 0 z', qY y) ∂(kZ1y y) ∂nuY0 := by
  have hm : Measurable (fun ω : ℕ → Obs => G (ω 1) (ω 2)) :=
    hG.comp (f := fun ω : ℕ → Obs => (ω 1, ω 2)) ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  rw [forced0_eq, Measure.lintegral_bind (measurable_forced_fun s z a).aemeasurable hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hGl : ∀ o, Measurable (G o) := fun o => hG.comp measurable_prodMk_left
  rw [lintegral_traj_one_two _ G hG, lintegral_trajKernel1 _ _ (hGl _)]
  simp [liftHist, dropDummy, y0of, Fin.snoc]
lemma forced1_eq (s : PHist 1) (z : EReal) (a : Bool) :
    forcedLaw M0 0 1 s z a = Kernel.traj (X := fun _ => Obs) (trajKernel M0 0) 2
      (liftHist 2 (Fin.snoc s ((z, a, qY (y0of s)) : Obs))) := by
  unfold forcedLaw contLaw
  change (Kernel.deterministic (fun p : PHist 1 × EReal × Bool => qY (y0of p.1))
    (measurable_qY.comp (measurable_y0of.comp measurable_fst)) (s, z, a)).bind _ = _
  rw [Kernel.deterministic_apply, Measure.dirac_bind (measurable_forced_fun s z a)]
lemma forced1_map (s : PHist 1) (z : EReal) (a : Bool) :
    (forcedLaw M0 0 1 s z a).map (fun ω => ω 2) = Measure.dirac ((z, a, qY (y0of s)) : Obs) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_pi_apply 2), forced1_eq, lintegral_traj_coord 2 _ 2 le_rfl f hf,
    lintegral_dirac]
  simp [liftHist, Fin.snoc]
instance nuY0_sfinite : SFinite nuY0 := by unfold nuY0; infer_instance
lemma measurable_pair12 : Measurable (fun ω : ℕ → Obs => (ω 1, ω 2)) :=
  (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
lemma measurable_gmap (z : EReal) (a : Bool) :
    Measurable (fun p : ℝ × EReal => (((z, a, p.1) : Obs), ((p.2, thr 0 p.2, qY p.1) : Obs))) := by
  have h1 := measurable_thr 0
  have h2 := measurable_qY
  fun_prop
lemma law_map2 : (law M0 0).map (fun ω => (ω 1, ω 2)) =
    (nuY0 ⊗ₘ kZ1y).map (fun p : ℝ × EReal =>
      ((((⊥ : EReal), false, p.1) : Obs), ((p.2, thr 0 p.2, qY p.1) : Obs))) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_pair12, lintegral_map hf (measurable_gmap ⊥ false),
    Measure.lintegral_compProd (f := fun p : ℝ × EReal => f ((((⊥ : EReal), false, p.1) : Obs),
      ((p.2, thr 0 p.2, qY p.1) : Obs))) (hf.comp (measurable_gmap ⊥ false))]
  exact law_two (fun o1 o2 => f (o1, o2)) hf
lemma forced0_map (s : PHist 0) (z : EReal) (a : Bool) :
    (forcedLaw M0 0 0 s z a).map (fun ω => (ω 1, ω 2)) =
    (nuY0 ⊗ₘ kZ1y).map (fun p : ℝ × EReal =>
      (((z, a, p.1) : Obs), ((p.2, thr 0 p.2, qY p.1) : Obs))) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_pair12, lintegral_map hf (measurable_gmap z a),
    Measure.lintegral_compProd (f := fun p : ℝ × EReal => f (((z, a, p.1) : Obs),
      ((p.2, thr 0 p.2, qY p.1) : Obs))) (hf.comp (measurable_gmap z a))]
  exact forced0_two s z a (fun o1 o2 => f (o1, o2)) hf
lemma retFrom_one (R : Resp) (ω : ℕ → Obs) : retFrom 1 1 R 1 ω = R.at ω 1 := by
  unfold retFrom
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    rw [if_neg]
    intro h
    have h' : 1 + j ≤ 1 := by exact_mod_cast h
    omega
lemma retFrom_zero (R : Resp) (ω : ℕ → Obs) : retFrom 1 1 R 0 ω = R.at ω 0 + R.at ω 1 := by
  unfold retFrom
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro j hj
    rw [if_neg]
    intro h
    have h' : 0 + j ≤ 1 := by exact_mod_cast h
    simp at hj; omega
lemma Rat_Y (ω : ℕ → Obs) (t : ℕ) : Resp.Y.at ω t = (ω (t + 1)).2.2 := rfl
lemma Rat_A (ω : ℕ → Obs) (t : ℕ) : Resp.A.at ω t = bval (ω (t + 1)).2.1 := rfl
theorem ae_Z0_bot : ∀ᵐ ω ∂(law M0 0), Zt ω 0 = ⊥ := by
  have hS : MeasurableSet {q : Obs × Obs | q.1.1 = ⊥} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton (⊥ : EReal))
  have h : ∀ᵐ q ∂((law M0 0).map (fun ω => (ω 1, ω 2))), q.1.1 = ⊥ := by
    rw [law_map2]
    exact (ae_map_iff (measurable_gmap ⊥ false).aemeasurable hS).2 (ae_of_all _ fun p => rfl)
  exact ae_of_ae_map measurable_pair12.aemeasurable h
lemma ae_onPolicy_t (M : Model) (c : ℝ) (t : ℕ) :
    ∀ᵐ ω ∂(law M c), (ω (t + 1)).2.1 = thr c (ω (t + 1)).1 := by
  have hS : MeasurableSet {o : Obs | o.2.1 = thr c o.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) ((measurable_thr c).comp measurable_fst)
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => Obs) (μ₀ := Measure.dirac (default : Obs)) (κ := trajKernel M c) (a := t)
  have hmeas : Measurable (fun x : ℕ → Obs => (Preorder.frestrictLe (π := fun _ => Obs) t x, x (t + 1))) :=
    (Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply _)
  have hS2 : MeasurableSet {q : (Iic t → Obs) × Obs | q.2.2.1 = thr c q.2.1} :=
    measurable_snd hS
  have h : ∀ᵐ q ∂((law M c).map (fun x : ℕ → Obs =>
      (Preorder.frestrictLe (π := fun _ => Obs) t x, x (t + 1)))), q.2.2.1 = thr c q.2.1 := by
    unfold law
    rw [← hmap, Measure.ae_compProd_iff hS2]
    refine ae_of_all _ fun x => ?_
    change ∀ᵐ o ∂(stepKernel M c t (dropDummy t x)), o.2.1 = thr c o.1
    unfold stepKernel
    rw [Kernel.map_apply _ (measurable_obsOf c)]
    exact (ae_map_iff (measurable_obsOf c).aemeasurable hS).2 (ae_of_all _ fun p => rfl)
  exact ae_of_ae_map hmeas.aemeasurable h
theorem ae_At_eq : ∀ᵐ ω ∂(law M0 0), ∀ t, At ω t = indGe 0 (Zt ω t) := by
  rw [ae_all_iff]
  intro t
  filter_upwards [ae_onPolicy_t M0 0 t] with ω hω
  unfold At indGe Zt
  rw [hω]
  simp only [thr, EReal.coe_zero]
  by_cases h : (0 : EReal) ≤ (ω (t + 1)).1 <;> simp [h]
theorem lintegral_ZY1 (g : EReal → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, g (Zt ω 1) (Yt ω 1) ∂(law M0 0) =
      ∫⁻ y, ((1 / 2 : ℝ≥0∞) * g ⊥ (qY y) +
        ∫⁻ z : ℝ, ENNReal.ofReal (f1 y z) * g (z : EReal) (qY y)) ∂nuY0 := by
  have hG : Measurable (Function.uncurry (fun (_ : Obs) (o2 : Obs) => g o2.1 o2.2.2)) :=
    hg.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have h := law_two (fun _ o2 => g o2.1 o2.2.2) hG
  simp only at h
  change ∫⁻ ω, g (ω 2).1 (ω 2).2.2 ∂(law M0 0) = _
  rw [h]
  refine lintegral_congr fun y => ?_
  rw [lintegral_kZ1y y (fun z => g z (qY y)) (hg.comp (measurable_id.prodMk measurable_const)),
    add_comm]
theorem lintegral_y0 (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (y0of (St ω 1)) ∂(law M0 0) = ∫⁻ y, g y ∂nuY0 := by
  have hG : Measurable (Function.uncurry (fun (o1 : Obs) (_ : Obs) => g o1.2.2)) :=
    hg.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have h := law_two (fun o1 _ => g o1.2.2) hG
  simp only at h
  change ∫⁻ ω, g (ω 1).2.2 ∂(law M0 0) = _
  rw [h]
  refine lintegral_congr fun y => ?_
  rw [lintegral_const, measure_univ, mul_one]
lemma integral_forced1 (s : PHist 1) (z : EReal) (a : Bool) (F : Obs → ℝ) (hF : Measurable F) :
    ∫ ω, F (ω 2) ∂(forcedLaw M0 0 1 s z a) = F (z, a, qY (y0of s)) := by
  rw [← integral_map (measurable_pi_apply 2).aemeasurable hF.aestronglyMeasurable, forced1_map,
    integral_dirac]
lemma lintegral_forced1 (s : PHist 1) (z : EReal) (a : Bool) (F : Obs → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (ω 2) ∂(forcedLaw M0 0 1 s z a) = F (z, a, qY (y0of s)) := by
  rw [← lintegral_map hF (measurable_pi_apply 2), forced1_map, lintegral_dirac]
lemma measurable_bval : Measurable bval := measurable_of_countable _
theorem Q_Y1 (s : PHist 1) (z : EReal) (a : Bool) : Q M0 1 1 0 .Y 1 s z a = qY (y0of s) := by
  unfold Q
  simp only [retFrom_one, Rat_Y]
  exact integral_forced1 s z a (fun o => o.2.2) (by fun_prop)
theorem Q_A1 (s : PHist 1) (z : EReal) (a : Bool) : Q M0 1 1 0 .A 1 s z a = bval a := by
  unfold Q
  simp only [retFrom_one, Rat_A]
  exact integral_forced1 s z a (fun o => bval o.2.1) (measurable_bval.comp (by fun_prop))
theorem m2_Y1 (s : PHist 1) (z : EReal) (a : Bool) :
    m2 M0 1 1 0 .Y 1 s z a = ENNReal.ofReal (qY (y0of s) ^ 2) := by
  unfold m2
  simp only [retFrom_one, Rat_Y]
  exact lintegral_forced1 s z a (fun o => ENNReal.ofReal (o.2.2 ^ 2)) (by fun_prop)
theorem m2_A1 (s : PHist 1) (z : EReal) (a : Bool) :
    m2 M0 1 1 0 .A 1 s z a = ENNReal.ofReal (bval a ^ 2) := by
  unfold m2
  simp only [retFrom_one, Rat_A]
  exact lintegral_forced1 s z a (fun o => ENNReal.ofReal (bval o.2.1 ^ 2))
    ((measurable_bval.comp (by fun_prop)).pow_const 2 |>.ennreal_ofReal)
theorem cross1 (s : PHist 1) (z : EReal) (a : Bool) :
    crossMoment M0 1 1 0 1 s z a = qY (y0of s) * bval a := by
  unfold crossMoment
  simp only [retFrom_one, Rat_Y, Rat_A]
  exact integral_forced1 s z a (fun o => o.2.2 * bval o.2.1)
    ((by fun_prop : Measurable fun o : Obs => o.2.2).mul (measurable_bval.comp (by fun_prop)))
lemma kZ1y_Ici (y : ℝ) : kZ1y y (Set.Ici 0) = ENNReal.ofReal (1 / 4) := by
  rw [← lintegral_indicator_one measurableSet_Ici,
    lintegral_kZ1y y _ (measurable_one.indicator measurableSet_Ici)]
  have hbot : (Set.Ici (0 : EReal)).indicator (1 : EReal → ℝ≥0∞) ⊥ = 0 := by
    rw [Set.indicator_of_notMem]
    simp
  rw [hbot, mul_zero, add_zero]
  have : (fun x : ℝ => ENNReal.ofReal (f1 y x) * (Set.Ici (0 : EReal)).indicator 1 (x : EReal)) =
      (Set.Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (f1 y x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  rw [this, lintegral_indicator measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_f1 y).integrableOn
      (ae_of_all _ fun x => f1_nonneg y x), setIntegral_f1]
lemma thr_pre_true : thr 0 ⁻¹' {true} = Set.Ici (0 : EReal) := by
  ext z; unfold thr
  by_cases h : ((0 : ℝ) : EReal) ≤ z
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true h, Set.mem_Ici, true_iff]
    simpa using h
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false h, Set.mem_Ici]
    simp only [EReal.coe_zero] at h
    simp [h]
lemma thr_pre_false : thr 0 ⁻¹' {false} = (Set.Ici (0 : EReal))ᶜ := by
  ext z; unfold thr
  by_cases h : ((0 : ℝ) : EReal) ≤ z
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true h, Set.mem_compl_iff,
      Set.mem_Ici]
    simp only [EReal.coe_zero] at h
    simp [h]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false h, Set.mem_compl_iff,
      Set.mem_Ici, true_iff]
    simpa using h
lemma kZ1y_Ici_compl (y : ℝ) : kZ1y y (Set.Ici 0)ᶜ = ENNReal.ofReal (3 / 4) := by
  rw [prob_compl_eq_one_sub measurableSet_Ici, kZ1y_Ici, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num
lemma lintegral_kZ1y_thr (y : ℝ) (h : Bool → ℝ≥0∞) :
    ∫⁻ z, h (thr 0 z) ∂(kZ1y y) = h true * ENNReal.ofReal (1 / 4) + h false * ENNReal.ofReal (3 / 4) := by
  rw [← lintegral_map (measurable_of_countable h) (measurable_thr 0), lintegral_fintype,
    Fintype.sum_bool, Measure.map_apply (measurable_thr 0) (measurableSet_singleton _),
    Measure.map_apply (measurable_thr 0) (measurableSet_singleton _), thr_pre_true, thr_pre_false,
    kZ1y_Ici, kZ1y_Ici_compl]
lemma integral_kZ1y_thr (y : ℝ) (H : Bool → ℝ) :
    ∫ z, H (thr 0 z) ∂(kZ1y y) = H true * (1 / 4) + H false * (3 / 4) := by
  rw [← integral_map (measurable_thr 0).aemeasurable (measurable_of_countable H).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite), Fintype.sum_bool, Measure.real, Measure.real,
    Measure.map_apply (measurable_thr 0) (measurableSet_singleton _),
    Measure.map_apply (measurable_thr 0) (measurableSet_singleton _), thr_pre_true, thr_pre_false,
    kZ1y_Ici, kZ1y_Ici_compl, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]
  ring
def Fp (h : ℝ → ℝ) : ℝ → ℝ := (Set.Ici (1 : ℝ)).indicator h
lemma pdf_eq (x : ℝ) : pdfY0 x = Fp (fun t => 5 / 4 * t ^ (-(7 : ℝ) / 2)) x +
    Fp (fun t => 5 / 4 * t ^ (-(7 : ℝ) / 2)) (-x) := by
  unfold pdfY0 Fp
  by_cases h1 : 1 ≤ x
  · have : ¬ (1 : ℝ) ≤ -x := by linarith
    simp [Set.indicator, h1, this, abs_of_pos (by linarith : (0 : ℝ) < x)]
  · by_cases h2 : x ≤ -1
    · have : (1 : ℝ) ≤ -x := by linarith
      simp [Set.indicator, h1, this, abs_of_neg (by linarith : x < 0)]
    · have : ¬ (1 : ℝ) ≤ -x := by linarith
      have h3 : ¬ (1 : ℝ) ≤ |x| := by rw [not_le, abs_lt]; constructor <;> linarith
      simp [Set.indicator, h1, this, h3]
lemma integrable_Fp (c a : ℝ) (ha : a < -1) : Integrable (Fp (fun t => c * t ^ a)) := by
  unfold Fp
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt ha one_pos).const_mul c
lemma integral_Fp (c a : ℝ) (ha : a < -1) : ∫ x, Fp (fun t => c * t ^ a) x = c * (-1 / (a + 1)) := by
  unfold Fp
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_Ioi_rpow_of_lt ha one_pos, Real.one_rpow]
lemma pdf_nonneg (x : ℝ) : 0 ≤ pdfY0 x := by
  unfold pdfY0; split_ifs
  · positivity
  · exact le_rfl
lemma measurable_pdf : Measurable pdfY0 := by
  unfold pdfY0
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
lemma integrable_pdf : Integrable pdfY0 := by
  have h := integrable_Fp (5 / 4) (-(7 : ℝ) / 2) (by norm_num)
  have : pdfY0 = fun x => Fp (fun t => 5 / 4 * t ^ (-(7 : ℝ) / 2)) x +
      Fp (fun t => 5 / 4 * t ^ (-(7 : ℝ) / 2)) (-x) := funext pdf_eq
  rw [this]
  exact h.add h.comp_neg
lemma integral_pdf : ∫ x, pdfY0 x = 1 := by
  have h := integrable_Fp (5 / 4) (-(7 : ℝ) / 2) (by norm_num)
  have : pdfY0 = fun x => Fp (fun t => 5 / 4 * t ^ (-(7 : ℝ) / 2)) x +
      Fp (fun t => 5 / 4 * t ^ (-(7 : ℝ) / 2)) (-x) := funext pdf_eq
  rw [this, integral_add h h.comp_neg,
    integral_neg_eq_self (fun x => Fp (fun t => 5 / 4 * t ^ (-(7 : ℝ) / 2)) x),
    integral_Fp _ _ (by norm_num)]
  norm_num
instance nuY0_prob : IsProbabilityMeasure nuY0 := by
  refine ⟨?_⟩
  unfold nuY0
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_pdf (ae_of_all _ pdf_nonneg), integral_pdf,
    ENNReal.ofReal_one]
lemma nuY0_dens_meas : Measurable (fun y => ENNReal.ofReal (pdfY0 y)) := measurable_pdf.ennreal_ofReal
lemma nuY0_dens_lt : ∀ᵐ y ∂(volume : Measure ℝ), ENNReal.ofReal (pdfY0 y) < ∞ :=
  ae_of_all _ fun _ => ENNReal.ofReal_lt_top
lemma integrable_nuY0_iff (g : ℝ → ℝ) : Integrable g nuY0 ↔ Integrable (fun x => pdfY0 x * g x) := by
  unfold nuY0
  rw [integrable_withDensity_iff_integrable_smul' nuY0_dens_meas nuY0_dens_lt]
  simp only [ENNReal.toReal_ofReal (pdf_nonneg _), smul_eq_mul]
lemma integral_nuY0 (g : ℝ → ℝ) : ∫ x, g x ∂nuY0 = ∫ x, pdfY0 x * g x := by
  unfold nuY0
  rw [integral_withDensity_eq_integral_toReal_smul nuY0_dens_meas nuY0_dens_lt]
  simp only [ENNReal.toReal_ofReal (pdf_nonneg _), smul_eq_mul]
lemma pdf_mul_id (x : ℝ) : pdfY0 x * x = Fp (fun t => 5 / 4 * t ^ (-(5 : ℝ) / 2)) x -
    Fp (fun t => 5 / 4 * t ^ (-(5 : ℝ) / 2)) (-x) := by
  have key : ∀ t : ℝ, 0 < t → 5 / 4 * t ^ (-(7 : ℝ) / 2) * t = 5 / 4 * t ^ (-(5 : ℝ) / 2) := by
    intro t ht
    have : (-(5 : ℝ) / 2) = (-(7 : ℝ) / 2) + 1 := by norm_num
    rw [this, Real.rpow_add_one ht.ne']; ring
  unfold pdfY0 Fp
  by_cases h1 : 1 ≤ x
  · have : ¬ (1 : ℝ) ≤ -x := by linarith
    simp only [abs_of_pos (by linarith : (0 : ℝ) < x), if_pos h1, Set.indicator, Set.mem_Ici, h1,
      this, if_true, if_false, sub_zero]
    exact key x (by linarith)
  · by_cases h2 : x ≤ -1
    · have : (1 : ℝ) ≤ -x := by linarith
      have h3 : (1 : ℝ) ≤ |x| := by rw [abs_of_neg (by linarith)]; exact this
      simp only [if_pos h3, abs_of_neg (by linarith : x < 0), Set.indicator, Set.mem_Ici, h1,
        this, if_true, if_false, zero_sub]
      have := key (-x) (by linarith)
      linarith
    · have : ¬ (1 : ℝ) ≤ -x := by linarith
      have h3 : ¬ (1 : ℝ) ≤ |x| := by rw [not_le, abs_lt]; constructor <;> linarith
      simp [Set.indicator, h1, this, h3]
lemma pdf_mul_qY (x : ℝ) : pdfY0 x * qY x = Fp (fun t => 5 / 4 * t ^ (-(19 : ℝ) / 8)) x := by
  unfold pdfY0 Fp qY
  by_cases h1 : 1 ≤ x
  · have h3 : (1 : ℝ) ≤ |x| := by rw [abs_of_pos (by linarith)]; exact h1
    simp only [if_pos h3, if_pos h1, abs_of_pos (by linarith : (0 : ℝ) < x), Set.indicator,
      Set.mem_Ici, h1, if_true]
    have : (-(19 : ℝ) / 8) = (-(7 : ℝ) / 2) + 9 / 8 := by norm_num
    rw [this, Real.rpow_add (by linarith)]; ring
  · simp [Set.indicator, h1]
lemma integrable_id_nuY0 : Integrable (fun y : ℝ => y) nuY0 := by
  rw [integrable_nuY0_iff]
  have h := integrable_Fp (5 / 4) (-(5 : ℝ) / 2) (by norm_num)
  simp only [pdf_mul_id]
  exact h.sub h.comp_neg
lemma integrable_qY_nuY0 : Integrable qY nuY0 := by
  rw [integrable_nuY0_iff]
  simp only [pdf_mul_qY]
  exact integrable_Fp _ _ (by norm_num)
lemma integral_id_nuY0 : ∫ y, y ∂nuY0 = 0 := by
  rw [integral_nuY0]
  have hodd : ∀ x, pdfY0 (-x) * (-x) = -(pdfY0 x * x) := by
    intro x; unfold pdfY0; rw [abs_neg]; ring
  have h := integral_neg_eq_self (fun x => pdfY0 x * x) volume
  simp only [hodd, integral_neg] at h
  linarith
lemma integral_y_add_qY : ∫ y, (y + qY y) ∂nuY0 = qbar := by
  rw [integral_add integrable_id_nuY0 integrable_qY_nuY0, integral_id_nuY0, zero_add]
  rfl
lemma integrable_y_add_qY : Integrable (fun y => y + qY y) nuY0 :=
  integrable_id_nuY0.add integrable_qY_nuY0
lemma integral_compProd_sep (u : ℝ → ℝ) (hu : Integrable u nuY0) (H : Bool → ℝ) :
    ∫ p, u p.1 * H (thr 0 p.2) ∂(nuY0 ⊗ₘ kZ1y) =
      (∫ y, u y ∂nuY0) * (H true * (1 / 4) + H false * (3 / 4)) := by
  have hfst : (nuY0 ⊗ₘ kZ1y).map Prod.fst = nuY0 := Measure.fst_compProd nuY0 kZ1y
  have hu1 : Integrable (fun p : ℝ × EReal => u p.1) (nuY0 ⊗ₘ kZ1y) := by
    have := (integrable_map_measure (f := Prod.fst) (μ := nuY0 ⊗ₘ kZ1y) (g := u)
      (by rw [hfst]; exact hu.aestronglyMeasurable) measurable_fst.aemeasurable).1 (by rw [hfst]; exact hu)
    exact this
  have hH : Measurable (fun p : ℝ × EReal => H (thr 0 p.2)) :=
    (measurable_of_countable H).comp ((measurable_thr 0).comp measurable_snd)
  have hint : Integrable (fun p : ℝ × EReal => u p.1 * H (thr 0 p.2)) (nuY0 ⊗ₘ kZ1y) :=
    hu1.mul_bdd (c := |H true| + |H false|) hH.aestronglyMeasurable (ae_of_all _ fun p => by
      cases thr 0 p.2 <;> simp [Real.norm_eq_abs] <;> positivity)
  rw [Measure.integral_compProd hint]
  simp_rw [integral_const_mul, integral_kZ1y_thr]
  rw [integral_mul_const]
lemma integral_forced0 (s : PHist 0) (z : EReal) (a : Bool) (F : Obs × Obs → ℝ) (hF : Measurable F) :
    ∫ ω, F (ω 1, ω 2) ∂(forcedLaw M0 0 0 s z a) =
      ∫ p, F (((z, a, p.1) : Obs), ((p.2, thr 0 p.2, qY p.1) : Obs)) ∂(nuY0 ⊗ₘ kZ1y) := by
  rw [← integral_map measurable_pair12.aemeasurable hF.aestronglyMeasurable, forced0_map,
    integral_map (measurable_gmap z a).aemeasurable hF.aestronglyMeasurable]
theorem Q_Y0 (s : PHist 0) (z : EReal) (a : Bool) : Q M0 1 1 0 .Y 0 s z a = qbar := by
  unfold Q
  simp only [retFrom_zero, Rat_Y]
  rw [integral_forced0 s z a (fun q => q.1.2.2 + q.2.2.2) (by fun_prop)]
  have := integral_compProd_sep (fun y => y + qY y) integrable_y_add_qY (fun _ => 1)
  simp only [mul_one] at this
  rw [this, integral_y_add_qY]; norm_num
theorem Q_A0 (s : PHist 0) (z : EReal) (a : Bool) : Q M0 1 1 0 .A 0 s z a = bval a + 1 / 4 := by
  unfold Q
  simp only [retFrom_zero, Rat_A]
  rw [integral_forced0 s z a (fun q => bval q.1.2.1 + bval q.2.2.1)
    ((measurable_bval.comp (by fun_prop)).add (measurable_bval.comp (by fun_prop)))]
  have := integral_compProd_sep (fun _ => 1) (integrable_const 1) (fun b => bval a + bval b)
  simp only [one_mul] at this
  rw [this, integral_const, probReal_univ, one_smul]
  cases a <;> norm_num [bval]
theorem cross0 (s : PHist 0) (z : EReal) (a : Bool) :
    crossMoment M0 1 1 0 0 s z a = qbar * (bval a + 1 / 4) := by
  unfold crossMoment
  simp only [retFrom_zero, Rat_Y, Rat_A]
  rw [integral_forced0 s z a (fun q => (q.1.2.2 + q.2.2.2) * (bval q.1.2.1 + bval q.2.2.1))
    ((by fun_prop : Measurable fun q : Obs × Obs => q.1.2.2 + q.2.2.2).mul
      ((measurable_bval.comp (by fun_prop)).add (measurable_bval.comp (by fun_prop))))]
  have := integral_compProd_sep (fun y => y + qY y) integrable_y_add_qY (fun b => bval a + bval b)
  rw [this, integral_y_add_qY]
  cases a <;> norm_num [bval] <;> ring
theorem m2_Y0 (s : PHist 0) (z : EReal) (a : Bool) :
    m2 M0 1 1 0 .Y 0 s z a = ∫⁻ y, ENNReal.ofReal ((y + qY y) ^ 2) ∂nuY0 := by
  unfold m2
  simp only [retFrom_zero, Rat_Y]
  rw [forced0_two s z a (fun o1 o2 => ENNReal.ofReal ((o1.2.2 + o2.2.2) ^ 2))
    (by fun_prop)]
  refine lintegral_congr fun y => ?_
  simp only
  rw [lintegral_const, measure_univ, mul_one]
theorem m2_A0 (s : PHist 0) (z : EReal) (a : Bool) :
    m2 M0 1 1 0 .A 0 s z a = ENNReal.ofReal (bval a ^ 2 + bval a / 2 + 1 / 4) := by
  unfold m2
  simp only [retFrom_zero, Rat_A]
  rw [forced0_two s z a (fun o1 o2 => ENNReal.ofReal ((bval o1.2.1 + bval o2.2.1) ^ 2))
    ((measurable_bval.comp (by fun_prop)).add (measurable_bval.comp (by fun_prop))
      |>.pow_const 2 |>.ennreal_ofReal)]
  have hin : ∀ y, ∫⁻ z', ENNReal.ofReal ((bval a + bval (thr 0 z')) ^ 2) ∂(kZ1y y) =
      ENNReal.ofReal (bval a ^ 2 + bval a / 2 + 1 / 4) := by
    intro y
    rw [lintegral_kZ1y_thr y (fun b => ENNReal.ofReal ((bval a + bval b) ^ 2)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    cases a <;> simp [bval] <;> norm_num
  simp only [hin, lintegral_const, measure_univ, mul_one]
end A
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
theorem ae_Z0_bot : type_of% @A.ae_Z0_bot := @A.ae_Z0_bot
theorem ae_At_eq : type_of% @A.ae_At_eq := @A.ae_At_eq
theorem lintegral_ZY1 : type_of% @A.lintegral_ZY1 := @A.lintegral_ZY1
theorem lintegral_y0 : type_of% @A.lintegral_y0 := @A.lintegral_y0
theorem St0_eq (ω : ℕ → Obs) : St ω 0 = (fun i => Fin.elim0 i) := by
  funext i; exact Fin.elim0 i
theorem Q_Y1 : type_of% @A.Q_Y1 := @A.Q_Y1
theorem Q_A1 : type_of% @A.Q_A1 := @A.Q_A1
theorem Q_Y0 : type_of% @A.Q_Y0 := @A.Q_Y0
theorem Q_A0 : type_of% @A.Q_A0 := @A.Q_A0
theorem m2_Y1 : type_of% @A.m2_Y1 := @A.m2_Y1
theorem m2_A1 : type_of% @A.m2_A1 := @A.m2_A1
theorem m2_Y0 : type_of% @A.m2_Y0 := @A.m2_Y0
theorem m2_A0 : type_of% @A.m2_A0 := @A.m2_A0
theorem cross1 : type_of% @A.cross1 := @A.cross1
theorem cross0 : type_of% @A.cross0 := @A.cross0
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
namespace B
namespace W
lemma phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma phi_le_one (x : ℝ) : phi x ≤ 1 := by
  unfold phi
  have h1 := Real.smoothTransition.le_one (x - 1)
  have h2 := Real.smoothTransition.le_one (2 - x)
  have h3 := Real.smoothTransition.nonneg (x - 1)
  have h4 := Real.smoothTransition.nonneg (2 - x)
  nlinarith
lemma phi_of_le_one {x : ℝ} (hx : x ≤ 1) : phi x = 0 := by
  unfold phi; rw [Real.smoothTransition.zero_of_nonpos (x := x - 1) (by linarith), zero_mul]
lemma phi_of_two_le {x : ℝ} (hx : 2 ≤ x) : phi x = 0 := by
  unfold phi; rw [Real.smoothTransition.zero_of_nonpos (x := 2 - x) (by linarith), mul_zero]
lemma phi_contDiff {n : ℕ∞} : ContDiff ℝ n phi := by
  unfold phi
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
lemma phi_continuous : Continuous phi := (phi_contDiff (n := 0)).continuous
lemma sgn_eq_zero {y : ℝ} (hy : |y| < 1) : sgn y = 0 := by
  unfold sgn
  rw [abs_lt] at hy
  rw [if_neg (by linarith), if_neg (by linarith)]
lemma abs_sgn_le (y : ℝ) : |sgn y| ≤ 1 := by
  unfold sgn; split_ifs <;> simp
lemma epsY_nonneg (y : ℝ) : 0 ≤ epsY y := by
  unfold epsY; positivity
lemma epsY_le {y : ℝ} (hy : 1 ≤ |y|) : epsY y ≤ 1 / 12 := by
  unfold epsY
  have : |y| ^ (-(1 : ℝ) / 8) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  linarith
lemma bump_term_zero_of_abs_gt {y z : ℝ} (hy : 1 ≤ |y|) (hz : 3 < |z|) :
    phi (|y| * z) - phi (|y| * (z - 1 / 2)) = 0 := by
  rcases lt_abs.mp hz with hz | hz
  · rw [phi_of_two_le (by nlinarith), phi_of_two_le (by nlinarith)]; simp
  · rw [phi_of_le_one (by nlinarith), phi_of_le_one (by nlinarith)]; simp
lemma f1_nonneg (y z : ℝ) : 0 ≤ f1 y z := by
  unfold f1
  by_cases hy : 1 ≤ |y|
  · by_cases hz : |z| ≤ 3
    · rw [if_pos hz]
      have hs := abs_sgn_le y
      have he := epsY_le hy
      have he0 := epsY_nonneg y
      have hd : |phi (|y| * z) - phi (|y| * (z - 1 / 2))| ≤ 1 := by
        rw [abs_le]
        have := phi_nonneg (|y| * z); have := phi_le_one (|y| * z)
        have := phi_nonneg (|y| * (z - 1 / 2)); have := phi_le_one (|y| * (z - 1 / 2))
        constructor <;> linarith
      have : |sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2)))| ≤ 1 / 12 := by
        rw [abs_mul, abs_mul, abs_of_nonneg he0]
        calc |sgn y| * epsY y * |phi (|y| * z) - phi (|y| * (z - 1 / 2))|
            ≤ 1 * (1 / 12) * 1 := by gcongr
          _ = 1 / 12 := by norm_num
      have := neg_abs_le (sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2))))
      linarith
    · rw [if_neg hz, bump_term_zero_of_abs_gt hy (lt_of_not_ge hz)]; simp
  · rw [sgn_eq_zero (lt_of_not_ge hy)]
    split_ifs <;> norm_num
lemma measurable_sgn : Measurable sgn := by
  unfold sgn
  exact Measurable.ite measurableSet_Ici measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
lemma measurable_epsY : Measurable epsY := by
  unfold epsY; fun_prop
lemma measurable_f1 : Measurable (Function.uncurry f1) := by
  have hb : Measurable (fun p : ℝ × ℝ => if |p.2| ≤ 3 then (1 / 12 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const
  have hp : Continuous phi := phi_continuous
  have h1 : Measurable (fun p : ℝ × ℝ => phi (|p.1| * p.2)) := by
    exact (hp.comp (by fun_prop)).measurable
  have h2 : Measurable (fun p : ℝ × ℝ => phi (|p.1| * (p.2 - 1 / 2))) := by
    exact (hp.comp (by fun_prop)).measurable
  have := hb.add (((measurable_sgn.comp measurable_fst).mul
    (measurable_epsY.comp measurable_fst)).mul (h1.sub h2))
  exact this
lemma measurable_f1_ennreal :
    Measurable (Function.uncurry fun y z => ENNReal.ofReal (f1 y z)) :=
  ENNReal.measurable_ofReal.comp measurable_f1
lemma integrable_bump {a : ℝ} (ha : 1 ≤ a) : Integrable (fun z : ℝ => phi (a * z)) := by
  apply Continuous.integrable_of_hasCompactSupport (phi_continuous.comp (by fun_prop))
  apply HasCompactSupport.intro (K := Icc (-2) 2) isCompact_Icc
  intro x hx
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact phi_of_le_one (by nlinarith)
  · exact phi_of_two_le (by nlinarith)
lemma base_eq (z : ℝ) : (if |z| ≤ 3 then (1 / 12 : ℝ) else 0) =
    (Icc (-3 : ℝ) 3).indicator (fun _ => (1 / 12 : ℝ)) z := by
  simp only [indicator, mem_Icc, abs_le]
lemma integrable_base : Integrable (fun z : ℝ => if |z| ≤ 3 then (1 / 12 : ℝ) else 0) := by
  simp_rw [base_eq]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
lemma integral_base : ∫ z : ℝ, (if |z| ≤ 3 then (1 / 12 : ℝ) else 0) = 1 / 2 := by
  simp_rw [base_eq]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
  norm_num
lemma integrable_f1 (y : ℝ) : Integrable (f1 y) := by
  by_cases hy : 1 ≤ |y|
  · unfold f1
    exact integrable_base.add (((integrable_bump hy).sub
      ((integrable_bump hy).comp_sub_right (1 / 2))).const_mul _)
  · have : f1 y = fun z => if |z| ≤ 3 then (1 / 12 : ℝ) else 0 := by
      funext z; unfold f1; rw [sgn_eq_zero (lt_of_not_ge hy)]; ring
    rw [this]; exact integrable_base
lemma integral_f1 (y : ℝ) : ∫ z, f1 y z = 1 / 2 := by
  by_cases hy : 1 ≤ |y|
  · unfold f1
    have h1 : Integrable (fun z : ℝ => phi (|y| * z)) := integrable_bump hy
    have h2 : Integrable (fun z : ℝ => phi (|y| * (z - 1 / 2))) :=
      (integrable_bump hy).comp_sub_right (1 / 2)
    have h12 : Integrable (fun z : ℝ => phi (|y| * z) - phi (|y| * (z - 1 / 2))) := h1.sub h2
    have hg : Integrable (fun z : ℝ =>
        sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2)))) := h12.const_mul _
    rw [integral_add integrable_base hg, integral_base, integral_const_mul,
      integral_sub h1 h2]
    rw [integral_sub_right_eq_self (fun z => phi (|y| * z)) (1 / 2 : ℝ)]
    ring
  · have : f1 y = fun z => if |z| ≤ 3 then (1 / 12 : ℝ) else 0 := by
      funext z; unfold f1; rw [sgn_eq_zero (lt_of_not_ge hy)]; ring
    rw [this]; exact integral_base
lemma lintegral_f1 (y : ℝ) : ∫⁻ z, ENNReal.ofReal (f1 y z) = 1 / 2 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_f1 y)
    (Eventually.of_forall (f1_nonneg y)), integral_f1]
  rw [ENNReal.ofReal_div_of_pos two_pos]; simp
lemma meas_image {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet ((fun x : ℝ => (x : EReal)) '' B) :=
  EReal.measurableEmbedding_coe.measurableSet_image' hB
lemma tsum_le1 {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (g : ℕ → α) :
    (∑' t : ℕ, if (t : ℕ∞) ≤ 1 then g t else 0) = g 0 + g 1 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro b hb
    have : ¬ ((b : ℕ∞) ≤ 1) := by
      intro h; have : b ≤ 1 := by exact_mod_cast h
      simp at hb; omega
    rw [if_neg this]
lemma dsum_one (x : ℕ → ℝ) : dsum 1 1 x = x 0 + x 1 := by
  unfold dsum; rw [tsum_le1]; simp
lemma le_one_cases {t : ℕ} (ht : (t : ℕ∞) ≤ 1) : t = 0 ∨ t = 1 := by
  have : t ≤ 1 := by exact_mod_cast ht
  omega
def gS (y z : ℝ) : ℝ := 1 / 12 + sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2)))
lemma f1_eq_gS {y z : ℝ} (hz : |z| ≤ 3) : f1 y z = gS y z := by
  unfold f1 gS; rw [if_pos hz]
lemma gS_continuous (y : ℝ) : Continuous (gS y) := by
  unfold gS
  exact continuous_const.add (continuous_const.mul
    ((phi_continuous.comp (continuous_const.mul continuous_id)).sub
      (phi_continuous.comp (continuous_const.mul (continuous_id.sub continuous_const)))))
lemma f1_contAt0 (y : ℝ) : ContinuousAt (f1 y) 0 := by
  have hev : gS y =ᶠ[𝓝 0] f1 y := by
    filter_upwards [Ioo_mem_nhds (show (-3:ℝ) < 0 by norm_num) (show (0:ℝ) < 3 by norm_num)]
      with z hz
    exact (f1_eq_gS (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)).symm
  exact ((gS_continuous y).continuousAt).congr hev
lemma f1_zero (y : ℝ) : f1 y 0 = 1 / 12 := by
  rw [f1_eq_gS (by norm_num)]; unfold gS
  rw [mul_zero, phi_of_le_one (by norm_num), phi_of_le_one (by nlinarith [abs_nonneg y])]
  ring
lemma nu_prob : IsProbabilityMeasure nuY0 := A.nuY0_prob
end W
open W
theorem cx_A3 : Assumption3 M0 1 1 0 f0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht s
    rcases le_one_cases ht with rfl | rfl
    · refine ⟨fun z => le_refl _, fun B hB => ?_⟩
      show (Kernel.const _ (Measure.dirac (⊥ : EReal))) s _ = _
      rw [Kernel.const_apply, Measure.dirac_apply' _ (meas_image hB)]
      simp [f0]
    · refine ⟨fun z => f1_nonneg _ z, fun B hB => ?_⟩
      show (kZ1y.comap y0of measurable_y0of) s _ = _
      rw [Kernel.comap_apply]; unfold kZ1y
      rw [add_apply, Kernel.map_apply _ measurable_coe_real_ereal, Kernel.const_apply,
        Measure.add_apply, Measure.map_apply measurable_coe_real_ereal (meas_image hB),
        Kernel.withDensity_apply' _ measurable_f1_ennreal, Measure.smul_apply,
        Measure.dirac_apply' _ (meas_image hB),
        preimage_image_eq _ (fun a b h => EReal.coe_injective h)]
      simp [f0]
  · intro t ht
    rcases le_one_cases ht with rfl | rfl
    · exact Eventually.of_forall (fun ω => continuousAt_const)
    · exact Eventually.of_forall (fun ω => f1_contAt0 _)
  · have : ∀ ω : ℕ → Obs, (∑' t : ℕ, (if (t : ℕ∞) ≤ 1 then
        ENNReal.ofReal ((1:ℝ) ^ t * f0 t (St ω t) 0) else 0)) = ENNReal.ofReal (1 / 12) := by
      intro ω; rw [tsum_le1]
      simp only [f0, pow_zero, pow_one, one_mul, ENNReal.ofReal_zero, zero_add]
      rw [f1_zero]
    simp_rw [this]; rw [lintegral_const, measure_univ, mul_one]; simp
lemma dQA0 (s : PHist 0) : dQ M0 1 1 0 .A 0 s = 1 := by
  unfold dQ; rw [Q_A0, Q_A0]; simp [bval]
lemma dQA1 (s : PHist 1) : dQ M0 1 1 0 .A 1 s = 1 := by
  unfold dQ; rw [Q_A1, Q_A1]; simp [bval]
lemma dQY0 (s : PHist 0) : dQ M0 1 1 0 .Y 0 s = 0 := by
  unfold dQ; rw [Q_Y0, Q_Y0, sub_self]
lemma dQY1 (s : PHist 1) : dQ M0 1 1 0 .Y 1 s = 0 := by
  unfold dQ; rw [Q_Y1, Q_Y1, sub_self]
theorem cx_A4 : Assumption4 M0 1 1 0 f0 := by
  refine ⟨?_, ?_⟩
  · intro t ht
    refine Eventually.of_forall (fun ω R a => ?_)
    rcases le_one_cases ht with rfl | rfl <;> cases R
    · simp_rw [Q_Y0]; exact continuousAt_const
    · simp_rw [Q_A0]; exact continuousAt_const
    · simp_rw [Q_Y1]; exact continuousAt_const
    · simp_rw [Q_A1]; exact continuousAt_const
  · have : ∀ ω : ℕ → Obs,
        dsum 1 1 (fun t => dQ M0 1 1 0 .A t (St ω t) * f0 t (St ω t) 0) = 1 / 12 := by
      intro ω; rw [dsum_one, dQA0, dQA1]
      simp only [f0]; rw [f1_zero]; ring
    simp_rw [this]; rw [integral_const]; simp
theorem cx_ratio9 : ratio9 M0 1 1 0 f0 = 0 := by
  unfold ratio9 gradSum; rw [dsum_one]; simp [dQY0, dQY1]
lemma muRaY_eq : muRa M0 1 1 0 f0 .Y true = muRa M0 1 1 0 f0 .Y false := by
  funext z; unfold muRa; rw [dsum_one, dsum_one]; simp only [Q_Y0, Q_Y1]
theorem cx_tauR_Y : tauR M0 1 1 0 f0 .Y = 0 := by
  unfold tauR dmu; rw [muRaY_eq, sub_self]
theorem cx_dmu2_Y : dmu2 M0 1 1 0 f0 .Y = 0 := by
  unfold dmu2; rw [muRaY_eq, sub_self]
theorem cx_biasRD (h : ℝ) : biasRD M0 1 1 0 f0 K0 h = 0 := by
  unfold biasRD; rw [cx_dmu2_Y, cx_ratio9]; simp
namespace W
lemma cast_le_one_iff (t : ℕ) : (t : ℕ∞) ≤ 1 ↔ t ≤ 1 := by
  constructor <;> intro h <;> exact_mod_cast h
def hq (q x : ℝ) : ℝ := (Ici (1 : ℝ)).indicator (fun x => x ^ q) x
lemma integrable_hq {q : ℝ} (hq1 : q < -1) : Integrable (hq q) := by
  unfold hq
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_rpow_of_lt hq1 one_pos
lemma pdf_mul_rpow (p y : ℝ) :
    pdfY0 y * |y| ^ p = 5 / 4 * (hq (p - 7 / 2) y + hq (p - 7 / 2) (-y)) := by
  unfold pdfY0 hq indicator
  simp only [mem_Ici]
  by_cases h1 : 1 ≤ y
  · rw [if_pos (by rw [abs_of_nonneg (by linarith)]; exact h1), if_pos h1, if_neg (by linarith),
      abs_of_nonneg (by linarith), mul_assoc, ← Real.rpow_add (by linarith),
      show (-(7 : ℝ) / 2 + p) = p - 7 / 2 by ring]
    ring
  · by_cases h2 : y ≤ -1
    · rw [if_pos (by rw [abs_of_neg (by linarith)]; linarith), if_neg h1, if_pos (by linarith),
        abs_of_neg (by linarith), mul_assoc, ← Real.rpow_add (by linarith),
        show (-(7 : ℝ) / 2 + p) = p - 7 / 2 by ring]
      ring
    · rw [if_neg (not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)),
        if_neg h1, if_neg (by linarith)]; ring
lemma pdfY0_nonneg' (y : ℝ) : 0 ≤ pdfY0 y := by
  unfold pdfY0; split_ifs <;> positivity
lemma measurable_pdfY0 : Measurable pdfY0 := by
  unfold pdfY0
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop)
    measurable_const
lemma lintegral_rpow_lt_top {p : ℝ} (hp : p < 5 / 2) :
    ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂nuY0 < ⊤ := by
  unfold nuY0
  rw [lintegral_withDensity_eq_lintegral_mul _ (f := fun y => ENNReal.ofReal (pdfY0 y))
    (ENNReal.measurable_ofReal.comp measurable_pdfY0) (g := fun y => ENNReal.ofReal (|y| ^ p))
    (ENNReal.measurable_ofReal.comp (by fun_prop))]
  simp only [Pi.mul_apply]
  simp_rw [← ENNReal.ofReal_mul (pdfY0_nonneg' _), pdf_mul_rpow]
  exact (((integrable_hq (by linarith)).add (integrable_hq (by linarith)).comp_neg).const_mul
    (5 / 4 : ℝ)).lintegral_lt_top
lemma lt_top_of_le_W (g : ℝ → ℝ≥0∞) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y, g y ≤ ENNReal.ofReal (c * (1 + |y| ^ (9 / 4 : ℝ)))) : ∫⁻ y, g y ∂nuY0 < ⊤ := by
  have := nu_prob
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  have e : ∀ y : ℝ, ENNReal.ofReal (c * (1 + |y| ^ (9 / 4 : ℝ))) =
      ENNReal.ofReal c * (1 + ENNReal.ofReal (|y| ^ (9 / 4 : ℝ))) := by
    intro y
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, lintegral_rpow_lt_top (by norm_num)⟩)
lemma qY_sq_le (y : ℝ) : qY y ^ 2 ≤ |y| ^ (9 / 4 : ℝ) := by
  unfold qY
  split_ifs with h
  · rw [abs_of_nonneg (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
lemma sq_le_W (y : ℝ) : y ^ 2 ≤ 1 + |y| ^ (9 / 4 : ℝ) := by
  have h0 : 0 ≤ |y| ^ (9 / 4 : ℝ) := by positivity
  by_cases h : |y| ≤ 1
  · have : y ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg y]
    linarith
  · push Not at h
    have : |y| ^ (2 : ℝ) ≤ |y| ^ (9 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
    rw [Real.rpow_two, sq_abs] at this
    linarith
lemma k_le (y : ℝ) : |sgn y| * epsY y ≤ 1 / 12 := by
  by_cases hy : 1 ≤ |y|
  · have := abs_sgn_le y; have := epsY_le hy; have := epsY_nonneg y
    nlinarith [abs_nonneg (sgn y)]
  · rw [sgn_eq_zero (lt_of_not_ge hy)]; norm_num
lemma k_nonneg (y : ℝ) : 0 ≤ |sgn y| * epsY y :=
  mul_nonneg (abs_nonneg _) (epsY_nonneg y)
lemma f1_le_one (y z : ℝ) : f1 y z ≤ 1 := by
  unfold f1
  have hd : |phi (|y| * z) - phi (|y| * (z - 1 / 2))| ≤ 1 := by
    rw [abs_le]
    have := phi_nonneg (|y| * z); have := phi_le_one (|y| * z)
    have := phi_nonneg (|y| * (z - 1 / 2)); have := phi_le_one (|y| * (z - 1 / 2))
    constructor <;> linarith
  have hb : (if |z| ≤ 3 then (1 / 12 : ℝ) else 0) ≤ 1 / 12 := by split_ifs <;> norm_num
  have h2 : sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2))) ≤ 1 / 12 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (epsY_nonneg y)]
    calc |sgn y| * epsY y * |phi (|y| * z) - phi (|y| * (z - 1 / 2))|
        ≤ (1 / 12) * 1 := mul_le_mul (k_le y) hd (abs_nonneg _) (by norm_num)
      _ = 1 / 12 := by norm_num
  linarith
lemma enorm_sq' (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
lemma sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
def L0 : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal ((y + qY y) ^ 2) ∂nuY0
lemma L0_lt_top : L0 < ⊤ := by
  refine lt_top_of_le_W _ 4 (by norm_num) (fun y => ENNReal.ofReal_le_ofReal ?_)
  have h1 := qY_sq_le y; have h2 := sq_le_W y
  nlinarith [sq_nonneg (y - qY y)]
def Bf0 : (t : ℕ) → PHist t → ℝ := fun _ _ => 1
def Bm20 : (t : ℕ) → PHist t → ℝ
  | 0 => fun _ => L0.toReal + 1
  | 1 => fun s => max (qY (y0of s) ^ 2) 1
  | (_ + 2) => fun _ => 1
def Bf20 (C : ℝ) : (t : ℕ) → PHist t → ℝ
  | 0 => fun _ => 1
  | 1 => fun s => 1 + 2 * C * (|sgn (y0of s)| * epsY (y0of s)) * y0of s ^ 2
  | (_ + 2) => fun _ => 1
def BQ20 : (t : ℕ) → PHist t → ℝ := fun _ _ => 1
lemma Q_const {t : ℕ} (ht : t = 0 ∨ t = 1) (R : Resp) (s : PHist t) (a : Bool) :
    ∃ c0 : ℝ, (fun z : ℝ => Q M0 1 1 0 R t s (z : EReal) a) = fun _ => c0 := by
  rcases ht with rfl | rfl <;> cases R
  · exact ⟨_, funext fun z => Q_Y0 s _ a⟩
  · exact ⟨_, funext fun z => Q_A0 s _ a⟩
  · exact ⟨_, funext fun z => Q_Y1 s _ a⟩
  · exact ⟨_, funext fun z => Q_A1 s _ a⟩
lemma m2_const {t : ℕ} (ht : t = 0 ∨ t = 1) (R : Resp) (s : PHist t) (a : Bool) :
    ∃ c0 : ℝ≥0∞, (fun z : ℝ => m2 M0 1 1 0 R t s (z : EReal) a) = fun _ => c0 := by
  rcases ht with rfl | rfl <;> cases R
  · exact ⟨_, funext fun z => m2_Y0 s _ a⟩
  · exact ⟨_, funext fun z => m2_A0 s _ a⟩
  · exact ⟨_, funext fun z => m2_Y1 s _ a⟩
  · exact ⟨_, funext fun z => m2_A1 s _ a⟩
lemma cross_const {t : ℕ} (ht : t = 0 ∨ t = 1) (s : PHist t) (a : Bool) :
    ∃ c0 : ℝ, (fun z : ℝ => crossMoment M0 1 1 0 t s (z : EReal) a) = fun _ => c0 := by
  rcases ht with rfl | rfl
  · exact ⟨_, funext fun z => cross0 s _ a⟩
  · exact ⟨_, funext fun z => cross1 s _ a⟩
lemma twice_const (c0 : ℝ) : TwiceDiffOn 0 (1 / 4) (fun _ : ℝ => c0) := by
  refine ⟨differentiableOn_const _, ?_⟩
  rw [derivWithin_fun_const]; exact differentiableOn_const _
lemma d2_const (c0 z : ℝ) : d2within 0 (1 / 4) (fun _ : ℝ => c0) z = 0 := by
  unfold d2within; rw [derivWithin_fun_const]
  exact congrFun (derivWithin_fun_const _ _) z
lemma hd_mul (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x) (a z : ℝ) :
    HasDerivAt (fun z => F (a * z)) (a * F' (a * z)) z := by
  have h1 : HasDerivAt (fun z => a * z) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  exact ((hF (a * z)).comp z h1).congr_deriv (by ring)
lemma hd_mul_sub (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x) (a b z : ℝ) :
    HasDerivAt (fun z => F (a * (z - b))) (a * F' (a * (z - b))) z := by
  have h1 : HasDerivAt (fun z => a * (z - b)) a z := by
    simpa using ((hasDerivAt_id z).sub_const b).const_mul a
  exact ((hF (a * (z - b))).comp z h1).congr_deriv (by ring)
lemma phi_hasDeriv (x : ℝ) : HasDerivAt phi (deriv phi x) x :=
  ((phi_contDiff (n := ⊤)).differentiable (by simp) x).hasDerivAt
lemma dphi_hasDeriv (x : ℝ) : HasDerivAt (deriv phi) (deriv (deriv phi) x) x := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv^[1] phi) :=
    (phi_contDiff (n := ⊤)).iterate_deriv 1
  exact ((h.differentiable (by simp)) x).hasDerivAt
lemma d2phi_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv (deriv phi) x| ≤ C := by
  have hc : Continuous (deriv^[2] phi) := ((phi_contDiff (n := ⊤)).iterate_deriv 2).continuous
  have hs : HasCompactSupport phi := by
    apply HasCompactSupport.intro (K := Icc 1 2) isCompact_Icc
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact phi_of_le_one hx.le
    · exact phi_of_two_le hx.le
  obtain ⟨C, hC⟩ := Continuous.bounded_above_of_compact_support hc hs.deriv.deriv
  refine ⟨C, le_trans (norm_nonneg _) (hC 0), fun x => ?_⟩
  have := hC x
  simpa [Real.norm_eq_abs] using this
def g1 (y z : ℝ) : ℝ :=
  sgn y * epsY y * (|y| * deriv phi (|y| * z) - |y| * deriv phi (|y| * (z - 1 / 2)))
def g2 (y z : ℝ) : ℝ :=
  sgn y * epsY y * (|y| * (|y| * deriv (deriv phi) (|y| * z)) -
    |y| * (|y| * deriv (deriv phi) (|y| * (z - 1 / 2))))
lemma gS_hasDeriv (y z : ℝ) : HasDerivAt (gS y) (g1 y z) z := by
  unfold gS g1
  exact (((hd_mul phi _ phi_hasDeriv |y| z).sub
    (hd_mul_sub phi _ phi_hasDeriv |y| (1 / 2) z)).const_mul _).const_add _
lemma g1_hasDeriv (y z : ℝ) : HasDerivAt (g1 y) (g2 y z) z := by
  unfold g1 g2
  exact ((((hd_mul _ _ dphi_hasDeriv |y| z).const_mul |y|).sub
    ((hd_mul_sub _ _ dphi_hasDeriv |y| (1 / 2) z).const_mul |y|)).const_mul _)
lemma g2_bound {C : ℝ} (hC : ∀ x, |deriv (deriv phi) x| ≤ C) (y z : ℝ) :
    |g2 y z| ≤ 2 * C * (|sgn y| * epsY y) * y ^ 2 := by
  unfold g2
  have e : sgn y * epsY y * (|y| * (|y| * deriv (deriv phi) (|y| * z)) -
      |y| * (|y| * deriv (deriv phi) (|y| * (z - 1 / 2)))) =
      (sgn y * epsY y * (|y| * |y|)) * (deriv (deriv phi) (|y| * z) -
        deriv (deriv phi) (|y| * (z - 1 / 2))) := by ring
  rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg (epsY_nonneg y), abs_mul_abs_self,
    abs_mul_self]
  have h1 : |deriv (deriv phi) (|y| * z) - deriv (deriv phi) (|y| * (z - 1 / 2))| ≤ 2 * C := by
    refine le_trans (abs_sub _ _) ?_
    linarith [hC (|y| * z), hC (|y| * (z - 1 / 2))]
  have h2 : 0 ≤ |sgn y| * epsY y * (y * y) := mul_nonneg (k_nonneg y) (mul_self_nonneg y)
  calc |sgn y| * epsY y * (y * y) * |deriv (deriv phi) (|y| * z) -
        deriv (deriv phi) (|y| * (z - 1 / 2))|
      ≤ |sgn y| * epsY y * (y * y) * (2 * C) := mul_le_mul_of_nonneg_left h1 h2
    _ = 2 * C * (|sgn y| * epsY y) * y ^ 2 := by ring
lemma window_abs {z : ℝ} (hz : z ∈ Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4)) : |z| ≤ 3 := by
  rw [mem_Icc] at hz; rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
lemma uniq_window : UniqueDiffOn ℝ (Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4)) :=
  uniqueDiffOn_Icc (by norm_num)
lemma derivWithin_f1 (y : ℝ) : EqOn (derivWithin (f1 y) (Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4)))
    (g1 y) (Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4)) := by
  intro z hz
  rw [derivWithin_congr (f := gS y) (fun x hx => f1_eq_gS (window_abs hx))
    (f1_eq_gS (window_abs hz))]
  exact (gS_hasDeriv y z).hasDerivWithinAt.derivWithin (uniq_window z hz)
lemma twice_f1 (y : ℝ) : TwiceDiffOn 0 (1 / 4) (f1 y) := by
  refine ⟨?_, ?_⟩
  · exact DifferentiableOn.congr (f := gS y)
      (fun z _ => (gS_hasDeriv y z).differentiableAt.differentiableWithinAt)
      (fun x hx => f1_eq_gS (window_abs hx))
  · exact DifferentiableOn.congr (f := g1 y)
      (fun z _ => (g1_hasDeriv y z).differentiableAt.differentiableWithinAt)
      (derivWithin_f1 y)
lemma d2_f1 (y z : ℝ) (hz : z ∈ Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4)) :
    d2within 0 (1 / 4) (f1 y) z = g2 y z := by
  unfold d2within
  rw [derivWithin_congr (derivWithin_f1 y) (derivWithin_f1 y hz)]
  exact (g1_hasDeriv y z).hasDerivWithinAt.derivWithin (uniq_window z hz)
end W
open W
theorem cx_A56 : Assumptions56 M0 1 1 0 f0 K0 := by
  have hnu := nu_prob
  obtain ⟨C, hC0, hC⟩ := d2phi_bounded
  refine ⟨1 / 4, Bf0, Bm20, ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩, ?_⟩
  · 
    refine ⟨?_, fun u => le_max_left _ _, fun u hu => ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
    · unfold K0; exact continuous_const.max (continuous_const.sub continuous_abs)
    · unfold K0; exact max_eq_left (by linarith)
    · unfold K0; norm_num
  · intro t ht
    refine Eventually.of_forall (fun ω R a => ?_)
    obtain ⟨c0, hc0⟩ := m2_const (le_one_cases ht) R (St ω t) a
    rw [hc0]; exact continuousAt_const
  · intro t ht
    rcases le_one_cases ht with rfl | rfl
    · refine ⟨measurable_const, measurable_const, Eventually.of_forall (fun ω => ⟨?_, ?_⟩)⟩
      · show 1 ≤ L0.toReal + 1
        linarith [ENNReal.toReal_nonneg (a := L0)]
      · intro z _
        refine ⟨?_, fun a => ?_⟩
        · show max (0 : ℝ) 1 ≤ 1
          norm_num
        · rw [m2_Y0]
          show L0 ≤ ENNReal.ofReal (L0.toReal + 1)
          calc L0 = ENNReal.ofReal L0.toReal := (ENNReal.ofReal_toReal L0_lt_top.ne).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    · refine ⟨measurable_const, ?_, Eventually.of_forall (fun ω => ⟨?_, ?_⟩)⟩
      · show Measurable (fun s : PHist 1 => max (qY (y0of s) ^ 2) 1)
        exact ((measurable_qY.comp measurable_y0of).pow_const 2).max measurable_const
      · show (1 : ℝ) ≤ max (qY (y0of (St ω 1)) ^ 2) 1
        exact le_max_right _ _
      · intro z _
        refine ⟨?_, fun a => ?_⟩
        · show max (f1 (y0of (St ω 1)) z) 1 ≤ 1
          exact max_le (f1_le_one _ _) le_rfl
        · rw [m2_Y1]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · 
    have e : ∀ ω : ℕ → Obs, (∑' t : ℕ, (if (t : ℕ∞) ≤ 1 then
        ENNReal.ofReal ((1 : ℝ) ^ t * Bm20 t (St ω t) * Bf0 t (St ω t)) else 0)) =
        ENNReal.ofReal (L0.toReal + 1) + ENNReal.ofReal (max (qY (y0of (St ω 1)) ^ 2) 1) := by
      intro ω; rw [tsum_le1]; simp only [Bm20, Bf0, pow_zero, pow_one, one_mul, mul_one]
    simp_rw [e]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have h := lintegral_y0 (fun y => ENNReal.ofReal (max (qY y ^ 2) 1))
      (ENNReal.measurable_ofReal.comp ((measurable_qY.pow_const 2).max measurable_const))
    rw [h]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ?_⟩
    refine lt_top_of_le_W _ 1 zero_le_one (fun y => ENNReal.ofReal_le_ofReal ?_)
    have := qY_sq_le y
    have : 0 ≤ |y| ^ (9 / 4 : ℝ) := by positivity
    rw [one_mul]; exact max_le (by linarith) (by linarith)
  · 
    set A : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂nuY0 with hA
    set B : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (qY y ^ 2) ∂nuY0 with hB
    have hAt : A < ⊤ := lt_top_of_le_W _ 1 zero_le_one
      (fun y => ENNReal.ofReal_le_ofReal (by rw [one_mul]; exact sq_le_W y))
    have hBt : B < ⊤ := lt_top_of_le_W _ 1 zero_le_one
      (fun y => ENNReal.ofReal_le_ofReal (by
        have := qY_sq_le y; rw [one_mul]; linarith))
    refine ⟨A.toReal + B.toReal, fun t ht => ?_⟩
    rcases le_one_cases ht with rfl | rfl
    · have h := lintegral_y0 (fun y => ‖y‖ₑ ^ 2) (by fun_prop)
      show ∫⁻ ω, ‖y0of (St ω 1)‖ₑ ^ 2 ∂(law M0 0) ≤ _
      rw [h]; simp_rw [enorm_sq']; rw [← hA]
      calc A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hAt.ne).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := B)])
    · have hm : Measurable (Function.uncurry fun (_ : EReal) (y : ℝ) => ‖y‖ₑ ^ 2) := by
        show Measurable (fun p : EReal × ℝ => ‖p.2‖ₑ ^ 2)
        fun_prop
      have h := lintegral_ZY1 (fun _ y => ‖y‖ₑ ^ 2) hm
      rw [h]
      have e2 : ∀ y : ℝ, (1 / 2 : ℝ≥0∞) * ‖qY y‖ₑ ^ 2 +
          ∫⁻ z : ℝ, ENNReal.ofReal (f1 y z) * ‖qY y‖ₑ ^ 2 = ENNReal.ofReal (qY y ^ 2) := by
        intro y
        rw [lintegral_mul_const (f := fun z => ENNReal.ofReal (f1 y z)) _
          (measurable_f1_ennreal.comp measurable_prodMk_left), lintegral_f1, ← add_mul,
          ENNReal.add_halves, one_mul, enorm_sq']
      simp_rw [e2]; rw [← hB]
      calc B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hBt.ne).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := A)])
  · 
    refine ⟨1 / 4, by norm_num, Bf20 C, BQ20, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have ht01 := le_one_cases ht
      refine ⟨?_, measurable_const, fun s => ⟨?_, fun R a => ?_, fun z hz => ⟨?_, fun a => ?_⟩⟩⟩
      · rcases ht01 with rfl | rfl
        · exact measurable_const
        · show Measurable (fun s : PHist 1 =>
            1 + 2 * C * (|sgn (y0of s)| * epsY (y0of s)) * y0of s ^ 2)
          have h1 : Measurable (fun s : PHist 1 => sgn (y0of s)) :=
            measurable_sgn.comp measurable_y0of
          have h2 : Measurable (fun s : PHist 1 => epsY (y0of s)) :=
            measurable_epsY.comp measurable_y0of
          have h3 := measurable_y0of
          fun_prop
      · rcases ht01 with rfl | rfl
        · exact twice_const 0
        · exact twice_f1 _
      · obtain ⟨c0, hc0⟩ := Q_const ht01 R s a
        rw [hc0]; exact twice_const c0
      · rcases ht01 with rfl | rfl
        · show max |d2within 0 (1 / 4) (fun _ : ℝ => (0 : ℝ)) z| 1 ≤ 1
          rw [d2_const]; norm_num
        · show max |d2within 0 (1 / 4) (f1 (y0of s)) z| 1 ≤
            1 + 2 * C * (|sgn (y0of s)| * epsY (y0of s)) * y0of s ^ 2
          rw [d2_f1 _ _ hz]
          have hb := g2_bound hC (y0of s) z
          have hk := k_nonneg (y0of s)
          have : 0 ≤ 2 * C * (|sgn (y0of s)| * epsY (y0of s)) * y0of s ^ 2 := by positivity
          exact max_le (by linarith) (by linarith)
      · obtain ⟨c1, hc1⟩ := Q_const ht01 .Y s a
        obtain ⟨c2, hc2⟩ := Q_const ht01 .A s a
        rw [hc1, hc2, d2_const, d2_const]
        show _ ≤ (1 : ℝ)
        norm_num
    · rw [tsum_le1]
      simp only [BQ20, Bf20, pow_zero, pow_one, one_mul, ENNReal.ofReal_one]
      rw [lintegral_const, measure_univ, mul_one]
      have h := lintegral_y0 (fun y => ENNReal.ofReal
          (1 + 2 * C * (|sgn y| * epsY y) * y ^ 2)) (by
        have h1 := measurable_sgn; have h2 := measurable_epsY
        apply ENNReal.measurable_ofReal.comp; fun_prop)
      rw [h]
      refine ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩
      refine lt_top_of_le_W _ (1 + 2 * C) (by linarith) (fun y => ENNReal.ofReal_le_ofReal ?_)
      have hk := k_le y; have hk0 := k_nonneg y
      have hW := sq_le_W y
      have h0 : 0 ≤ |y| ^ (9 / 4 : ℝ) := by positivity
      have h1 : (|sgn y| * epsY y) * y ^ 2 ≤ 1 + |y| ^ (9 / 4 : ℝ) := by
        have : (|sgn y| * epsY y) * y ^ 2 ≤ 1 * y ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
        linarith
      have h2 : 2 * C * ((|sgn y| * epsY y) * y ^ 2) ≤ 2 * C * (1 + |y| ^ (9 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
    · have key : ∀ F : ℕ → ℕ → ℝ≥0∞, (∑' t : ℕ, ∑' t' : ℕ,
          (if (t : ℕ∞) ≤ 1 ∧ (t' : ℕ∞) ≤ 1 ∧ t < t' then F t t' else 0)) = F 0 1 := by
        intro F
        rw [tsum_eq_single 0]
        · rw [tsum_eq_single 1]
          · simp
          · intro t' ht'
            rw [if_neg]
            simp only [cast_le_one_iff, not_and]
            intro _ h1 h2; omega
        · intro t ht0
          refine ENNReal.tsum_eq_zero.mpr (fun t' => if_neg ?_)
          simp only [cast_le_one_iff, not_and]
          intro h1 h2 h3; omega
      rw [key]
      simp only [Bm20, Bf0, mul_one]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have h := lintegral_y0 (fun y => ENNReal.ofReal
          (Real.sqrt (L0.toReal + 1) * Real.sqrt (max (qY y ^ 2) 1))) (by
        apply ENNReal.measurable_ofReal.comp
        exact measurable_const.mul
          (((measurable_qY.pow_const 2).max measurable_const).sqrt))
      rw [h]
      refine lt_top_of_le_W _ (2 * Real.sqrt (L0.toReal + 1)) (by positivity)
        (fun y => ENNReal.ofReal_le_ofReal ?_)
      have hq := qY_sq_le y
      have h0 : 0 ≤ |y| ^ (9 / 4 : ℝ) := by positivity
      have hm : max (qY y ^ 2) 1 ≤ 1 + |y| ^ (9 / 4 : ℝ) := max_le (by linarith) (by linarith)
      have hs : Real.sqrt (max (qY y ^ 2) 1) ≤ 2 * (1 + |y| ^ (9 / 4 : ℝ)) := by
        have := sqrt_le_one_add (le_trans zero_le_one (le_max_right (qY y ^ 2) 1))
        linarith
      have hL : 0 ≤ Real.sqrt (L0.toReal + 1) := Real.sqrt_nonneg _
      calc Real.sqrt (L0.toReal + 1) * Real.sqrt (max (qY y ^ 2) 1)
          ≤ Real.sqrt (L0.toReal + 1) * (2 * (1 + |y| ^ (9 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hs hL
        _ = 2 * Real.sqrt (L0.toReal + 1) * (1 + |y| ^ (9 / 4 : ℝ)) := by ring
    · intro t ht
      refine Eventually.of_forall (fun ω a => ?_)
      obtain ⟨c0, hc0⟩ := cross_const (le_one_cases ht) (St ω t) a
      rw [hc0]; exact continuousAt_const
theorem cx_cond : Thm5Conditions M0 1 1 0 f0 K0 h0 Tn0 := by
  have hpos : ∀ n : ℕ, 0 < h0 n := fun n => Real.rpow_pos_of_pos (by positivity) _
  refine ⟨⟨⟨one_pos, le_rfl, fun h => absurd h (by simp)⟩, cx_A3, cx_A4, cx_A56,
    ⟨fun k hk n => ?_, fun h => absurd h (by simp)⟩, hpos, ?_, fun h => absurd h (by simp)⟩, ?_⟩
  · have : k = 1 := by exact_mod_cast hk.symm
    simp [Tn0, this]
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (hpos n).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  · have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ ((4 : ℝ) / 5) / 2) atTop atTop := by
      refine Tendsto.atTop_div_const (by norm_num) ?_
      exact (tendsto_rpow_atTop (by norm_num)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : ((n : ℝ) + 1) ^ ((4 : ℝ) / 5) = ((n : ℝ) + 1) * h0 n := by
      unfold h0
      rw [show (4 : ℝ) / 5 = 1 + (-(1 : ℝ) / 5) by norm_num, Real.rpow_add hp, Real.rpow_one]
    rw [e]
    have := hpos n
    nlinarith
end B
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
instance nuY0_prob : type_of% @BO.nuY0_prob := @BO.nuY0_prob
theorem cx_A3 : type_of% @B.cx_A3 := @B.cx_A3
theorem cx_A4 : type_of% @B.cx_A4 := @B.cx_A4
theorem cx_A56 : type_of% @B.cx_A56 := @B.cx_A56
theorem cx_cond : type_of% @B.cx_cond := @B.cx_cond
theorem cx_ratio9 : type_of% @B.cx_ratio9 := @B.cx_ratio9
theorem cx_tauR_Y : type_of% @B.cx_tauR_Y := @B.cx_tauR_Y
theorem cx_dmu2_Y : type_of% @B.cx_dmu2_Y := @B.cx_dmu2_Y
theorem cx_biasRD : type_of% @B.cx_biasRD := @B.cx_biasRD
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
noncomputable section
namespace DynThreshRD
namespace CX
def quad2 (A0 A1 A2 B0 B1 a b : ℝ) : ℝ :=
  A0 * a ^ 2 + 2 * A1 * a * b + A2 * b ^ 2 - 2 * B0 * a - 2 * B1 * b
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
namespace C
lemma phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma phi_le_one (x : ℝ) : phi x ≤ 1 := by
  unfold phi
  calc Real.smoothTransition (x - 1) * Real.smoothTransition (2 - x) ≤ 1 * 1 :=
        mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := by norm_num
lemma phi_of_le_one {x : ℝ} (hx : x ≤ 1) : phi x = 0 := by
  unfold phi; rw [Real.smoothTransition.zero_of_nonpos (show x - 1 ≤ 0 by linarith), zero_mul]
lemma phi_of_two_le {x : ℝ} (hx : 2 ≤ x) : phi x = 0 := by
  unfold phi; rw [Real.smoothTransition.zero_of_nonpos (show 2 - x ≤ 0 by linarith), mul_zero]
lemma continuous_phi : Continuous phi := by
  unfold phi
  exact (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))
lemma measurable_pdfY0 : Measurable pdfY0 := by
  unfold pdfY0
  exact Measurable.ite (measurableSet_le measurable_const measurable_id.abs)
    (by fun_prop) measurable_const
lemma measurable_sgn : Measurable sgn := by
  unfold sgn
  exact Measurable.ite measurableSet_Ici measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
lemma measurable_epsY : Measurable epsY := by
  unfold epsY; fun_prop
lemma measurable_f1 : Measurable (Function.uncurry f1) := by
  unfold f1
  have hp := continuous_phi.measurable
  refine Measurable.add ?_ ?_
  · exact Measurable.ite (measurableSet_le (measurable_snd.abs) measurable_const)
      measurable_const measurable_const
  · refine ((measurable_sgn.comp measurable_fst).mul (measurable_epsY.comp measurable_fst)).mul ?_
    exact (hp.comp (measurable_fst.abs.mul measurable_snd)).sub
      (hp.comp (measurable_fst.abs.mul (measurable_snd.sub measurable_const)))
lemma pdfY0_nonneg (y : ℝ) : 0 ≤ pdfY0 y := by
  unfold pdfY0; split_ifs <;> [positivity; exact le_rfl]
lemma pdfY0_neg (y : ℝ) : pdfY0 (-y) = pdfY0 y := by simp [pdfY0]
lemma sgn_neg (y : ℝ) : sgn (-y) = - sgn y := by
  unfold sgn
  by_cases h1 : 1 ≤ y
  · have : ¬ (1 ≤ -y) := by linarith
    have h2 : -y ≤ -1 := by linarith
    simp [h1, this, h2]
  · by_cases h2 : y ≤ -1
    · have : 1 ≤ -y := by linarith
      simp [h1, h2, this]
    · have a : ¬ (1 ≤ -y) := by linarith
      have b : ¬ (-y ≤ -1) := by linarith
      simp [h1, h2, a, b]
lemma epsY_neg (y : ℝ) : epsY (-y) = epsY y := by simp [epsY]
lemma abs_sgn_eps_le (y : ℝ) : |sgn y * epsY y| ≤ 1 / 12 := by
  unfold sgn epsY
  by_cases h1 : 1 ≤ y
  · have hy : |y| = y := abs_of_pos (by linarith)
    simp only [h1, if_true, one_mul, hy]
    have : y ^ (-(1:ℝ) / 8) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    rw [abs_of_nonneg (by positivity)]; linarith
  · by_cases h2 : y ≤ -1
    · have hy : |y| = -y := abs_of_neg (by linarith)
      simp only [h1, if_false, h2, if_true, hy]
      have : (-y) ^ (-(1:ℝ) / 8) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have h0 : 0 ≤ (-y) ^ (-(1:ℝ) / 8) := Real.rpow_nonneg (by linarith) _
      rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg (div_nonneg h0 (by norm_num))]; linarith
    · simp [h1, h2]
lemma f1_window (y z : ℝ) (hz : |z| ≤ 1 / 4) :
    f1 y z = 1 / 12 + sgn y * epsY y * phi (|y| * z) := by
  unfold f1
  have h3 : |z| ≤ 3 := by linarith
  have : phi (|y| * (z - 1 / 2)) = 0 := by
    apply phi_of_le_one
    have : z - 1 / 2 ≤ 0 := by linarith [le_abs_self z]
    nlinarith [abs_nonneg y]
  rw [if_pos h3, this, sub_zero]
lemma f1_window_nonneg (y z : ℝ) (hz : |z| ≤ 1 / 4) : 0 ≤ f1 y z := by
  rw [f1_window y z hz]
  have h := abs_sgn_eps_le y
  have h1 := phi_nonneg (|y| * z)
  have h2 := phi_le_one (|y| * z)
  have : -(1/12) ≤ sgn y * epsY y := (abs_le.mp h).1
  have : sgn y * epsY y ≤ 1/12 := (abs_le.mp h).2
  nlinarith
lemma f1_window_le (y z : ℝ) (hz : |z| ≤ 1 / 4) : f1 y z ≤ 1 / 6 := by
  rw [f1_window y z hz]
  have h := abs_sgn_eps_le y
  have h1 := phi_nonneg (|y| * z)
  have h2 := phi_le_one (|y| * z)
  have : -(1/12) ≤ sgn y * epsY y := (abs_le.mp h).1
  have : sgn y * epsY y ≤ 1/12 := (abs_le.mp h).2
  nlinarith
lemma lintegral_nu (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F y ∂nuY0 = ∫⁻ y, ENNReal.ofReal (pdfY0 y) * F y := by
  unfold nuY0
  exact lintegral_withDensity_eq_lintegral_mul _
    (f := fun y => ENNReal.ofReal (pdfY0 y)) (ENNReal.measurable_ofReal.comp measurable_pdfY0) hF
lemma lintegral_pdf : ∫⁻ y, ENNReal.ofReal (pdfY0 y) = 1 := by
  have h := (nuY0_prob).measure_univ
  unfold nuY0 at h
  rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
lemma integrable_pdf : Integrable pdfY0 := by
  refine ⟨measurable_pdfY0.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall pdfY0_nonneg), lintegral_pdf]
  exact ENNReal.one_lt_top
lemma integral_pdf : ∫ y, pdfY0 y = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall pdfY0_nonneg)
    measurable_pdfY0.aestronglyMeasurable, lintegral_pdf]
  simp
lemma integral_odd (F : ℝ → ℝ) (hF : ∀ y, F (-y) = - F y) : ∫ y, F y = 0 := by
  have h := integral_neg_eq_self F (volume : Measure ℝ)
  simp only [hF, integral_neg] at h
  linarith
lemma lintegral_f1_nu (z : ℝ) (hz : |z| ≤ 1 / 4) :
    ∫⁻ y, ENNReal.ofReal (f1 y z) ∂nuY0 = ENNReal.ofReal (1 / 12) := by
  have hm : Measurable (fun y => f1 y z) := measurable_f1.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_nu (fun y => ENNReal.ofReal (f1 y z)) (ENNReal.measurable_ofReal.comp hm)]
  have hnn : ∀ y, 0 ≤ pdfY0 y * f1 y z := fun y =>
    mul_nonneg (pdfY0_nonneg y) (f1_window_nonneg y z hz)
  have hint : Integrable (fun y => pdfY0 y * f1 y z) := by
    refine Integrable.mono' (integrable_pdf.mul_const (1/6))
      (measurable_pdfY0.mul hm).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)]
    exact mul_le_mul_of_nonneg_left (f1_window_le y z hz) (pdfY0_nonneg y)
  have : (fun y => ENNReal.ofReal (pdfY0 y) * ENNReal.ofReal (f1 y z)) =
      fun y => ENNReal.ofReal (pdfY0 y * f1 y z) := by
    funext y; rw [ENNReal.ofReal_mul (pdfY0_nonneg y)]
  rw [this, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  congr 1
  have hsplit : (fun y => pdfY0 y * f1 y z) =
      fun y => pdfY0 y * (1 / 12) + pdfY0 y * (sgn y * epsY y * phi (|y| * z)) := by
    funext y; rw [f1_window y z hz]; ring
  have hb : Integrable (fun y => pdfY0 y * (sgn y * epsY y * phi (|y| * z))) := by
    refine Integrable.mono' (integrable_pdf.mul_const (1/12))
      ((measurable_pdfY0.mul ((measurable_sgn.mul measurable_epsY).mul
        (continuous_phi.measurable.comp (measurable_id.abs.mul measurable_const))))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pdfY0_nonneg y)]
    apply mul_le_mul_of_nonneg_left _ (pdfY0_nonneg y)
    rw [abs_mul]
    calc |sgn y * epsY y| * |phi (|y| * z)| ≤ (1/12) * 1 :=
          mul_le_mul (abs_sgn_eps_le y) (by rw [abs_of_nonneg (phi_nonneg _)]; exact phi_le_one _)
            (abs_nonneg _) (by norm_num)
      _ = 1/12 := by norm_num
  rw [hsplit, integral_add (integrable_pdf.mul_const _) hb, integral_mul_const, integral_pdf,
    integral_odd]
  · norm_num
  · intro y; rw [pdfY0_neg, sgn_neg, epsY_neg, abs_neg]; ring
lemma qY_nonneg (y : ℝ) : 0 ≤ qY y := by
  unfold qY; split_ifs with h
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl
lemma pdf_qY (y : ℝ) : pdfY0 y * qY y = if 1 ≤ y then (5 / 4) * y ^ (-(19 : ℝ) / 8) else 0 := by
  by_cases h : 1 ≤ y
  · have hy : |y| = y := abs_of_pos (by linarith)
    have h1 : 1 ≤ |y| := by rw [hy]; exact h
    simp only [pdfY0, qY, if_pos h, hy]
    rw [mul_assoc, ← Real.rpow_add (by linarith)]; norm_num
  · simp [qY, h]
lemma integrableOn_rpow_Ici (a : ℝ) (ha : a < -1) : IntegrableOn (fun y : ℝ => y ^ a) (Ici 1) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_rpow_of_lt ha one_pos
lemma integrable_pdf_qY : Integrable (fun y => pdfY0 y * qY y) := by
  have : (fun y => pdfY0 y * qY y) = (Ici (1:ℝ)).indicator (fun y => (5 / 4) * y ^ (-(19 : ℝ) / 8)) := by
    funext y; rw [pdf_qY]; simp [Set.indicator, Set.mem_Ici]
  rw [this, integrable_indicator_iff measurableSet_Ici]
  exact (integrableOn_rpow_Ici _ (by norm_num)).const_mul _
lemma qbar_eq : qbar = ∫ y, pdfY0 y * qY y := by
  unfold qbar nuY0
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun y => ENNReal.ofReal (pdfY0 y)) (ENNReal.measurable_ofReal.comp measurable_pdfY0)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext y; rw [ENNReal.toReal_ofReal (pdfY0_nonneg y), smul_eq_mul]
lemma qbar_nonneg : 0 ≤ qbar := by
  rw [qbar_eq]; exact integral_nonneg fun y => mul_nonneg (pdfY0_nonneg y) (qY_nonneg y)
lemma pdf_qY_bump (y z : ℝ) : pdfY0 y * qY y * (sgn y * epsY y * phi (|y| * z)) =
    if 1 ≤ y then (5 / 48) * (y ^ (-(5 : ℝ) / 2) * phi (y * z)) else 0 := by
  rw [pdf_qY]
  by_cases h : 1 ≤ y
  · have hy : |y| = y := abs_of_pos (by linarith)
    simp only [if_pos h, sgn, epsY, hy, one_mul]
    have : y ^ (-(19 : ℝ) / 8) * y ^ (-(1 : ℝ) / 8) = y ^ (-(5 : ℝ) / 2) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [← this]; ring
  · simp [h]
lemma J_pos (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    ∫ y in Ioi (1:ℝ), y ^ (-(5 : ℝ) / 2) * phi (y * z) = z ^ ((3 : ℝ) / 2) * Iphi := by
  set g : ℝ → ℝ := fun x => x ^ (-(5 : ℝ) / 2) * phi x with hg
  have h1 : ∫ y in Ioi (1:ℝ), y ^ (-(5 : ℝ) / 2) * phi (y * z) =
      ∫ y in Ioi (1:ℝ), z ^ ((5 : ℝ) / 2) * g (y * z) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 ≤ y := le_of_lt (lt_trans one_pos hy)
    simp only [hg]
    rw [Real.mul_rpow hy0 hz.le]
    have : z ^ ((5 : ℝ) / 2) * z ^ (-(5 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hz]; norm_num
    calc y ^ (-(5 : ℝ) / 2) * phi (y * z)
        = (z ^ ((5 : ℝ) / 2) * z ^ (-(5 : ℝ) / 2)) * y ^ (-(5 : ℝ) / 2) * phi (y * z) := by
          rw [this, one_mul]
      _ = _ := by ring
  have h2 : ∫ x in Ioi z, g x = Iphi := by
    have hind : ∀ x, g x = (Ioc (1:ℝ) 2).indicator g x := by
      intro x
      by_cases hx : x ∈ Ioc (1:ℝ) 2
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        simp only [hg]
        rcases hx with hx | hx
        · rw [phi_of_le_one hx, mul_zero]
        · rw [phi_of_two_le hx.le, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hind x),
      setIntegral_indicator measurableSet_Ioc]
    have : Ioi z ∩ Ioc (1:ℝ) 2 = Ioc 1 2 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith [h.1], h⟩
    rw [this, ← intervalIntegral.integral_of_le (by norm_num)]
    rfl
  rw [h1, integral_const_mul, integral_comp_mul_right_Ioi g 1 hz, one_mul, h2, smul_eq_mul,
    ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hz]
  norm_num
lemma J_nonpos (z : ℝ) (hz : z ≤ 0) :
    ∫ y in Ioi (1:ℝ), y ^ (-(5 : ℝ) / 2) * phi (y * z) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have : y * z ≤ 1 := by
    have : 0 ≤ y := le_of_lt (lt_trans one_pos hy)
    nlinarith
  rw [phi_of_le_one this, mul_zero]
lemma lintegral_f1q_nu (z : ℝ) (hz : |z| ≤ 1 / 4) :
    ∫⁻ y, ENNReal.ofReal (f1 y z) * ENNReal.ofReal (qY y) ∂nuY0 =
      ENNReal.ofReal (qbar / 12 + 5 / 48 * Iphi * (max z 0) ^ ((3 : ℝ) / 2)) := by
  have hm : Measurable (fun y => f1 y z) := measurable_f1.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_nu (fun y => ENNReal.ofReal (f1 y z) * ENNReal.ofReal (qY y))
    ((ENNReal.measurable_ofReal.comp hm).mul (ENNReal.measurable_ofReal.comp measurable_qY))]
  have hnn : ∀ y, 0 ≤ pdfY0 y * qY y * f1 y z := fun y =>
    mul_nonneg (mul_nonneg (pdfY0_nonneg y) (qY_nonneg y)) (f1_window_nonneg y z hz)
  have hpq := integrable_pdf_qY
  have hmpq : Measurable (fun y => pdfY0 y * qY y) := measurable_pdfY0.mul measurable_qY
  have hint : Integrable (fun y => pdfY0 y * qY y * f1 y z) := by
    refine Integrable.mono' (hpq.mul_const (1/6))
      (hmpq.mul hm).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)]
    exact mul_le_mul_of_nonneg_left (f1_window_le y z hz)
      (mul_nonneg (pdfY0_nonneg y) (qY_nonneg y))
  have : (fun y => ENNReal.ofReal (pdfY0 y) * (ENNReal.ofReal (f1 y z) * ENNReal.ofReal (qY y))) =
      fun y => ENNReal.ofReal (pdfY0 y * qY y * f1 y z) := by
    funext y
    rw [ENNReal.ofReal_mul (mul_nonneg (pdfY0_nonneg y) (qY_nonneg y)),
      ENNReal.ofReal_mul (pdfY0_nonneg y)]
    ring
  rw [this, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  congr 1
  have hsplit : (fun y => pdfY0 y * qY y * f1 y z) =
      fun y => pdfY0 y * qY y * (1 / 12) + pdfY0 y * qY y * (sgn y * epsY y * phi (|y| * z)) := by
    funext y; rw [f1_window y z hz]; ring
  have hb : Integrable (fun y => pdfY0 y * qY y * (sgn y * epsY y * phi (|y| * z))) := by
    refine Integrable.mono' (hpq.mul_const (1/12))
      ((hmpq.mul ((measurable_sgn.mul measurable_epsY).mul
        (continuous_phi.measurable.comp (measurable_id.abs.mul measurable_const))))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pdfY0_nonneg y) (qY_nonneg y))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pdfY0_nonneg y) (qY_nonneg y))
    rw [abs_mul]
    calc |sgn y * epsY y| * |phi (|y| * z)| ≤ (1/12) * 1 :=
          mul_le_mul (abs_sgn_eps_le y) (by rw [abs_of_nonneg (phi_nonneg _)]; exact phi_le_one _)
            (abs_nonneg _) (by norm_num)
      _ = 1/12 := by norm_num
  have hbump : ∫ y, pdfY0 y * qY y * (sgn y * epsY y * phi (|y| * z)) =
      5 / 48 * ∫ y in Ioi (1:ℝ), y ^ (-(5 : ℝ) / 2) * phi (y * z) := by
    have : (fun y => pdfY0 y * qY y * (sgn y * epsY y * phi (|y| * z))) =
        (Ici (1:ℝ)).indicator (fun y => (5 / 48) * (y ^ (-(5 : ℝ) / 2) * phi (y * z))) := by
      funext y; rw [pdf_qY_bump]; simp [Set.indicator, Set.mem_Ici]
    rw [this, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  rw [hsplit, integral_add (hpq.mul_const _) hb, integral_mul_const, ← qbar_eq, hbump]
  rcases le_or_gt z 0 with h0 | h0
  · rw [J_nonpos z h0, max_eq_right h0, Real.zero_rpow (by norm_num)]; ring
  · have hz1 : z ≤ 1 := by linarith [le_abs_self z]
    rw [J_pos z h0 hz1, max_eq_left h0.le]; ring
lemma measurable_Zt1 : Measurable (fun ω : ℕ → Obs => Zt ω 1) :=
  measurable_fst.comp (measurable_pi_apply 2)
lemma measurable_Yt1 : Measurable (fun ω : ℕ → Obs => Yt ω 1) :=
  measurable_snd.comp (measurable_snd.comp (measurable_pi_apply 2))
lemma ae_Yt1_nonneg : ∀ᵐ ω ∂(law M0 0), 0 ≤ Yt ω 1 := by
  have hg : Measurable (Function.uncurry
      (fun (_ : EReal) (y : ℝ) => (Iio (0:ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) y)) :=
    (measurable_const.indicator measurableSet_Iio).comp measurable_snd
  have h := lintegral_ZY1 _ hg
  have hz : ∀ y, (Iio (0:ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) (qY y) = 0 := fun y => by
    simp [Set.indicator, not_lt.mpr (qY_nonneg y)]
  simp only [hz, mul_zero, zero_add, lintegral_zero] at h
  have hmY : Measurable (fun ω : ℕ → Obs => (Iio (0:ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) (Yt ω 1)) :=
    (measurable_const.indicator measurableSet_Iio).comp measurable_Yt1
  rw [lintegral_eq_zero_iff hmY] at h
  filter_upwards [h] with ω hω
  by_contra hneg
  rw [not_le] at hneg
  simp [Set.indicator, hneg] at hω
lemma integral_core (G : EReal → ℝ) (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z) (hGbot : G ⊥ = 0)
    (hsupp : ∀ z : ℝ, G z ≠ 0 → |z| ≤ 1 / 4)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hΨ0 : ∀ y, 0 ≤ y → 0 ≤ Ψ y)
    (m : ℝ → ℝ) (hm : Measurable m) (hm0 : ∀ z, |z| ≤ 1 / 4 → 0 ≤ m z)
    (hmv : ∀ z, |z| ≤ 1 / 4 →
      ∫⁻ y, ENNReal.ofReal (f1 y z) * ENNReal.ofReal (Ψ (qY y)) ∂nuY0 = ENNReal.ofReal (m z)) :
    ∫ ω, G (Zt ω 1) * Ψ (Yt ω 1) ∂(law M0 0) = ∫ z : ℝ, G z * m z := by
  have hF : Measurable (fun ω : ℕ → Obs => G (Zt ω 1) * Ψ (Yt ω 1)) :=
    (hG.comp measurable_Zt1).mul (hΨ.comp measurable_Yt1)
  rw [integral_eq_lintegral_of_nonneg_ae
    (by filter_upwards [ae_Yt1_nonneg] with ω hω using mul_nonneg (hG0 _) (hΨ0 _ hω))
    hF.aestronglyMeasurable]
  have hg : Measurable (Function.uncurry
      (fun (z : EReal) (y : ℝ) => ENNReal.ofReal (G z * Ψ y))) :=
    ENNReal.measurable_ofReal.comp ((hG.comp measurable_fst).mul (hΨ.comp measurable_snd))
  rw [lintegral_ZY1 (fun (z : EReal) (y : ℝ) => ENNReal.ofReal (G z * Ψ y)) hg]
  simp only [hGbot, zero_mul, ENNReal.ofReal_zero, mul_zero, zero_add]
  have hcoe : Measurable (fun z : ℝ => G (z : EReal)) := hG.comp measurable_coe_real_ereal
  have hmeas2 : Measurable (Function.uncurry fun (y z : ℝ) =>
      ENNReal.ofReal (f1 y z) * ENNReal.ofReal (G (z : EReal) * Ψ (qY y))) :=
    (ENNReal.measurable_ofReal.comp measurable_f1).mul
      (ENNReal.measurable_ofReal.comp ((hcoe.comp measurable_snd).mul
        (hΨ.comp (measurable_qY.comp measurable_fst))))
  rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  have hpt : ∀ z : ℝ, ∫⁻ y, ENNReal.ofReal (f1 y z) * ENNReal.ofReal (G (z : EReal) * Ψ (qY y)) ∂nuY0
      = ENNReal.ofReal (G z * m z) := by
    intro z
    by_cases hz0 : G (z : EReal) = 0
    · simp [hz0]
    have hz := hsupp z hz0
    have : (fun y => ENNReal.ofReal (f1 y z) * ENNReal.ofReal (G (z : EReal) * Ψ (qY y))) =
        fun y => ENNReal.ofReal (G (z : EReal)) * (ENNReal.ofReal (f1 y z) * ENNReal.ofReal (Ψ (qY y))) := by
      funext y; rw [ENNReal.ofReal_mul (hG0 _)]; ring
    have hmy : Measurable (fun y => ENNReal.ofReal (f1 y z) * ENNReal.ofReal (Ψ (qY y))) :=
      (ENNReal.measurable_ofReal.comp
      (measurable_f1.comp (measurable_id.prodMk measurable_const))).mul
      (ENNReal.measurable_ofReal.comp (hΨ.comp measurable_qY))
    rw [this, lintegral_const_mul _ hmy, hmv z hz,
      ← ENNReal.ofReal_mul (hG0 _)]
  simp_rw [hpt]
  rw [← integral_eq_lintegral_of_nonneg_ae]
  · refine Eventually.of_forall fun z => ?_
    by_cases hz0 : G (z : EReal) = 0
    · simp [hz0]
    · exact mul_nonneg (hG0 _) (hm0 z (hsupp z hz0))
  · exact (hcoe.mul hm).aestronglyMeasurable
theorem Iphi_pos : 0 < Iphi := by
  have hc : ContinuousOn (fun x : ℝ => x ^ (-(5:ℝ)/2) * phi x) (uIcc 1 2) :=
    (continuousOn_id.rpow_const (fun x hx => Or.inl (by
      rw [uIcc_of_le (by norm_num)] at hx; simp only [id]; linarith [hx.1]))).mul
      continuous_phi.continuousOn
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hc.intervalIntegrable
    (fun x hx => mul_pos (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
      (mul_pos (Real.smoothTransition.pos_of_pos (by linarith [hx.1]))
        (Real.smoothTransition.pos_of_pos (by linarith [hx.2])))) (by norm_num)
lemma tri_rpow (h : ℝ) (hh : 0 < h) (r : ℝ) (hr : 0 ≤ r) :
    ∫ z in (0:ℝ)..h, (1 - z / h) * z ^ r = h ^ (r + 1) * (1 / (r + 1) - 1 / (r + 2)) := by
  have e : EqOn (fun z : ℝ => (1 - z / h) * z ^ r) (fun z => z ^ r - h⁻¹ * z ^ (r + 1))
      (uIcc 0 h) := by
    intro z hz
    rw [uIcc_of_le hh.le] at hz
    simp only
    rw [Real.rpow_add_one' hz.1 (by linarith)]
    field_simp
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith),
    Real.zero_rpow (by linarith), Real.rpow_add_one hh.ne' (r + 1)]
  have h1 : r + 1 ≠ 0 := by linarith
  have h2 : r + 2 ≠ 0 := by linarith
  have h3 : r + 1 + 1 = r + 2 := by ring
  rw [h3]
  field_simp
  ring
lemma kw_bot (h : ℝ) : kw K0 h 0 ⊥ = 0 := by simp [kw]
lemma kw_nonneg (h : ℝ) (z : EReal) : 0 ≤ kw K0 h 0 z := by
  unfold kw K0; split_ifs
  · exact le_rfl
  · exact le_max_left _ _
lemma kw_coe (h : ℝ) (hh : 0 < h) (z : ℝ) : kw K0 h 0 (z : EReal) = max 0 (1 - |z| / h) := by
  simp only [kw, K0, EReal.coe_ne_bot, if_false, EReal.toReal_coe, sub_zero]
  rw [abs_div, abs_abs, abs_of_pos hh]
lemma indGe_coe (z : ℝ) : indGe 0 (z : EReal) = if 0 ≤ z then 1 else 0 := by
  simp [indGe]
lemma measurable_kw (h : ℝ) : Measurable (kw K0 h 0) := by
  unfold kw K0
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (measurable_const.max (measurable_const.sub
      ((measurable_ereal_toReal.sub_const _).abs.div_const _).abs))
lemma measurable_indGe : Measurable (indGe 0) := by
  unfold indGe
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const
def GRw (h : ℝ) (j : ℕ) (z : EReal) : ℝ := kw K0 h 0 z * indGe 0 z * (z.toReal - 0) ^ j
def GLw (h : ℝ) (j : ℕ) (z : EReal) : ℝ := kw K0 h 0 z * (1 - indGe 0 z) * (-(z.toReal - 0)) ^ j
lemma measurable_GR (h : ℝ) (j : ℕ) : Measurable (GRw h j) :=
  ((measurable_kw h).mul measurable_indGe).mul ((measurable_ereal_toReal.sub_const _).pow_const _)
lemma measurable_GL (h : ℝ) (j : ℕ) : Measurable (GLw h j) :=
  ((measurable_kw h).mul (measurable_const.sub measurable_indGe)).mul
    ((measurable_ereal_toReal.sub_const _).neg.pow_const _)
lemma GR_nonneg (h : ℝ) (j : ℕ) (z : EReal) : 0 ≤ GRw h j z := by
  unfold GRw indGe
  split_ifs with hz
  · exact mul_nonneg (mul_nonneg (kw_nonneg h z) zero_le_one)
      (pow_nonneg (by rw [sub_zero]; exact EReal.toReal_nonneg hz) _)
  · simp
lemma GL_nonneg (h : ℝ) (j : ℕ) (z : EReal) : 0 ≤ GLw h j z := by
  unfold GLw indGe
  split_ifs with hz
  · simp
  · rw [not_le] at hz
    refine mul_nonneg (mul_nonneg (kw_nonneg h z) (by norm_num)) (pow_nonneg ?_ _)
    rw [sub_zero, neg_nonneg]
    exact EReal.toReal_nonpos hz.le
lemma GR_bot (h : ℝ) (j : ℕ) : GRw h j ⊥ = 0 := by simp [GRw, kw_bot]
lemma GL_bot (h : ℝ) (j : ℕ) : GLw h j ⊥ = 0 := by simp [GLw, kw_bot]
lemma kw_supp (h : ℝ) (hh : 0 < h) (z : ℝ) (hz : kw K0 h 0 (z : EReal) ≠ 0) : |z| < h := by
  rw [kw_coe h hh] at hz
  by_contra hc
  rw [not_lt] at hc
  apply hz
  apply max_eq_left
  rw [sub_nonpos, le_div_iff₀ hh]
  linarith
lemma GR_supp (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) (j : ℕ) (z : ℝ) (hz : GRw h j z ≠ 0) :
    |z| ≤ 1 / 4 := by
  have : kw K0 h 0 (z : EReal) ≠ 0 := fun h0 => hz (by simp [GRw, h0])
  linarith [kw_supp h hh z this]
lemma GL_supp (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) (j : ℕ) (z : ℝ) (hz : GLw h j z ≠ 0) :
    |z| ≤ 1 / 4 := by
  have : kw K0 h 0 (z : EReal) ≠ 0 := fun h0 => hz (by simp [GLw, h0])
  linarith [kw_supp h hh z this]
lemma GR_coe_mul (h : ℝ) (hh : 0 < h) (j : ℕ) (m : ℝ → ℝ) (z : ℝ) :
    GRw h j z * m z = (Icc 0 h).indicator (fun z => (1 - z / h) * z ^ j * m z) z := by
  unfold GRw
  rw [kw_coe h hh, indGe_coe, EReal.toReal_coe, sub_zero]
  by_cases h0 : 0 ≤ z
  · by_cases h1 : z ≤ h
    · have hm : 0 ≤ 1 - |z| / h := by
        rw [abs_of_nonneg h0, sub_nonneg, div_le_one hh]; exact h1
      rw [indicator_of_mem (show z ∈ Icc 0 h from ⟨h0, h1⟩), max_eq_right hm, abs_of_nonneg h0, if_pos h0]; ring
    · rw [indicator_of_notMem (fun hz => h1 hz.2)]
      have : 1 - |z| / h ≤ 0 := by
        rw [abs_of_nonneg h0, sub_nonpos, le_div_iff₀ hh]; linarith
      rw [max_eq_left this]; ring
  · rw [indicator_of_notMem (fun hz => h0 hz.1), if_neg h0]; ring
lemma GL_coe_mul (h : ℝ) (hh : 0 < h) (j : ℕ) (m : ℝ → ℝ) (z : ℝ) :
    GLw h j z * m z = (Ioo (-h) 0).indicator (fun z => (1 + z / h) * (-z) ^ j * m z) z := by
  unfold GLw
  rw [kw_coe h hh, indGe_coe, EReal.toReal_coe, sub_zero]
  by_cases h0 : 0 ≤ z
  · rw [indicator_of_notMem (fun hz => (not_lt.mpr h0) hz.2), if_pos h0]; ring
  · rw [not_le] at h0
    by_cases h1 : -h < z
    · have hm : 0 ≤ 1 - |z| / h := by
        rw [abs_of_neg h0, sub_nonneg, div_le_one hh]; linarith
      rw [indicator_of_mem (show z ∈ Ioo (-h) 0 from ⟨h1, h0⟩), max_eq_right hm, abs_of_neg h0, if_neg (not_le.mpr h0)]
      ring
    · rw [indicator_of_notMem (fun hz => h1 hz.1)]
      have : 1 - |z| / h ≤ 0 := by
        rw [abs_of_neg h0, sub_nonpos, le_div_iff₀ hh]; linarith
      rw [max_eq_left this]; ring
lemma hpow_cast (h : ℝ) (_hh : 0 < h) (j : ℕ) : h ^ ((j : ℝ) + 1) = h ^ (j + 1) := by
  rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
lemma right_int (h : ℝ) (hh : 0 < h) (j : ℕ) (m : ℝ → ℝ) :
    ∫ z : ℝ, GRw h j z * m z = ∫ z in (0:ℝ)..h, (1 - z / h) * z ^ j * m z := by
  simp_rw [GR_coe_mul h hh j m]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh.le]
lemma left_int (h : ℝ) (hh : 0 < h) (j : ℕ) (m : ℝ → ℝ) :
    ∫ z : ℝ, GLw h j z * m z = ∫ z in (-h)..0, (1 + z / h) * (-z) ^ j * m z := by
  simp_rw [GL_coe_mul h hh j m]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
lemma left_tri (h : ℝ) (hh : 0 < h) (j : ℕ) :
    ∫ z in (-h)..0, (1 + z / h) * (-z) ^ j = h ^ (j + 1) * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) := by
  have := intervalIntegral.integral_comp_neg (a := -h) (b := 0)
    (fun u : ℝ => (1 - u / h) * u ^ (j : ℝ))
  simp only [neg_zero, neg_neg] at this
  have e : (fun z : ℝ => (1 + z / h) * (-z) ^ j) = fun z => (1 - -z / h) * (-z) ^ (j : ℝ) := by
    funext z; rw [Real.rpow_natCast]; ring
  rw [e, this, tri_rpow h hh j (Nat.cast_nonneg j), hpow_cast h hh]
lemma right_tri (h : ℝ) (hh : 0 < h) (j : ℕ) :
    ∫ z in (0:ℝ)..h, (1 - z / h) * z ^ j = h ^ (j + 1) * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) := by
  have e : (fun z : ℝ => (1 - z / h) * z ^ j) = fun z => (1 - z / h) * z ^ (j : ℝ) := by
    funext z; rw [Real.rpow_natCast]
  rw [e, tri_rpow h hh j (Nat.cast_nonneg j), hpow_cast h hh]
lemma hmv_one (z : ℝ) (hz : |z| ≤ 1 / 4) :
    ∫⁻ y, ENNReal.ofReal (f1 y z) * ENNReal.ofReal ((fun _ => (1:ℝ)) (qY y)) ∂nuY0 =
      ENNReal.ofReal ((fun _ => (1/12 : ℝ)) z) := by
  simp only [ENNReal.ofReal_one, mul_one]
  exact lintegral_f1_nu z hz
def mY (z : ℝ) : ℝ := qbar / 12 + 5 / 48 * Iphi * (max z 0) ^ ((3 : ℝ) / 2)
lemma measurable_mY : Measurable mY :=
  measurable_const.add (measurable_const.mul ((measurable_id.max measurable_const).pow_const _))
lemma mY_nonneg (z : ℝ) : 0 ≤ mY z := by
  unfold mY
  have := Iphi_pos
  have := qbar_nonneg
  have : 0 ≤ (max z 0) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (le_max_right _ _) _
  positivity
lemma hmv_Y (z : ℝ) (hz : |z| ≤ 1 / 4) :
    ∫⁻ y, ENNReal.ofReal (f1 y z) * ENNReal.ofReal ((fun y : ℝ => y) (qY y)) ∂nuY0 =
      ENNReal.ofReal (mY z) :=
  lintegral_f1q_nu z hz
theorem mom_run_right (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) (j : ℕ) :
    ∫ ω, kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1) * zc 0 ω 1 ^ j ∂(law M0 0) =
      h ^ (j + 1) / (12 * ((j + 1) * (j + 2))) := by
  have e : (fun ω : ℕ → Obs => kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1) * zc 0 ω 1 ^ j) =
      fun ω => GRw h j (Zt ω 1) * (fun _ => (1:ℝ)) (Yt ω 1) := by
    funext ω; exact (mul_one _).symm
  rw [e, integral_core (GRw h j) (measurable_GR h j) (GR_nonneg h j) (GR_bot h j)
    (GR_supp h hh hh' j) (fun _ => (1:ℝ)) measurable_const (fun _ _ => zero_le_one)
    (fun _ => (1/12 : ℝ)) measurable_const (fun _ _ => by norm_num) hmv_one,
    right_int h hh j]
  have e2 : (fun z : ℝ => (1 - z / h) * z ^ j * (fun _ => (1/12 : ℝ)) z) =
      fun z => (1/12) * ((1 - z / h) * z ^ j) := by funext z; simp only; ring
  rw [e2, intervalIntegral.integral_const_mul, right_tri h hh j]
  field_simp
  ring
theorem mom_run_left (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) (j : ℕ) :
    ∫ ω, kw K0 h 0 (Zt ω 1) * (1 - indGe 0 (Zt ω 1)) * zc 0 ω 1 ^ j ∂(law M0 0) =
      (-1) ^ j * h ^ (j + 1) / (12 * ((j + 1) * (j + 2))) := by
  have e : (fun ω : ℕ → Obs => kw K0 h 0 (Zt ω 1) * (1 - indGe 0 (Zt ω 1)) * zc 0 ω 1 ^ j) =
      fun ω => (-1) ^ j * (GLw h j (Zt ω 1) * (fun _ => (1:ℝ)) (Yt ω 1)) := by
    funext ω
    simp only [GLw, zc, mul_one]
    have : ((Zt ω 1).toReal - 0) ^ j = (-1) ^ j * (-((Zt ω 1).toReal - 0)) ^ j := by
      rw [← mul_pow]; ring
    rw [this]; ring
  rw [e, integral_const_mul, integral_core (GLw h j) (measurable_GL h j) (GL_nonneg h j) (GL_bot h j)
    (GL_supp h hh hh' j) (fun _ => (1:ℝ)) measurable_const (fun _ _ => zero_le_one)
    (fun _ => (1/12 : ℝ)) measurable_const (fun _ _ => by norm_num) hmv_one,
    left_int h hh j]
  have e2 : (fun z : ℝ => (1 + z / h) * (-z) ^ j * (fun _ => (1/12 : ℝ)) z) =
      fun z => (1/12) * ((1 + z / h) * (-z) ^ j) := by funext z; simp only; ring
  rw [e2, intervalIntegral.integral_const_mul, left_tri h hh j]
  field_simp
  ring
theorem mom_resp_right (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) (j : ℕ) :
    ∫ ω, kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1) * zc 0 ω 1 ^ j * Yt ω 1 ∂(law M0 0) =
      h ^ (j + 1) * (qbar / (12 * ((j + 1) * (j + 2))) +
        5 / 48 * Iphi * h ^ ((3 : ℝ) / 2) *
          (1 / ((j : ℝ) + 5 / 2) - 1 / ((j : ℝ) + 7 / 2))) := by
  have e : (fun ω : ℕ → Obs => kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1) * zc 0 ω 1 ^ j * Yt ω 1) =
      fun ω => GRw h j (Zt ω 1) * (fun y : ℝ => y) (Yt ω 1) := rfl
  rw [e, integral_core (GRw h j) (measurable_GR h j) (GR_nonneg h j) (GR_bot h j)
    (GR_supp h hh hh' j) (fun y : ℝ => y) measurable_id (fun _ hy => hy)
    mY measurable_mY (fun z _ => mY_nonneg z) hmv_Y, right_int h hh j]
  have hr : (0:ℝ) ≤ (j:ℝ) + 3 / 2 := by positivity
  have e2 : EqOn (fun z : ℝ => (1 - z / h) * z ^ j * mY z)
      (fun z => qbar / 12 * ((1 - z / h) * z ^ j) +
        5 / 48 * Iphi * ((1 - z / h) * z ^ ((j:ℝ) + 3 / 2))) (uIcc 0 h) := by
    intro z hz
    rw [uIcc_of_le hh.le] at hz
    simp only [mY]
    rw [max_eq_left hz.1, Real.rpow_add' hz.1 (by positivity), Real.rpow_natCast]
    ring
  have hc : Continuous (fun z : ℝ => (1 - z / h) * z ^ ((j:ℝ) + 3 / 2)) :=
    (continuous_const.sub (continuous_id.div_const h)).mul (Real.continuous_rpow_const hr)
  have hc2 : Continuous (fun z : ℝ => (1 - z / h) * z ^ j) :=
    (continuous_const.sub (continuous_id.div_const h)).mul (continuous_pow j)
  rw [intervalIntegral.integral_congr e2, intervalIntegral.integral_add
    ((hc2.intervalIntegrable _ _).const_mul _) ((hc.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    right_tri h hh j, tri_rpow h hh _ hr,
    show (j:ℝ) + 3 / 2 + 1 = ((j:ℝ) + 1) + 3 / 2 by ring, Real.rpow_add hh, hpow_cast h hh,
    show (j:ℝ) + 3 / 2 + 2 = (j:ℝ) + 7 / 2 by ring,
    show (j:ℝ) + 1 + 3 / 2 = (j:ℝ) + 5 / 2 by ring]
  field_simp
  ring
theorem mom_resp_left (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) (j : ℕ) :
    ∫ ω, kw K0 h 0 (Zt ω 1) * (1 - indGe 0 (Zt ω 1)) * zc 0 ω 1 ^ j * Yt ω 1 ∂(law M0 0) =
      (-1) ^ j * h ^ (j + 1) * qbar / (12 * ((j + 1) * (j + 2))) := by
  have e : (fun ω : ℕ → Obs => kw K0 h 0 (Zt ω 1) * (1 - indGe 0 (Zt ω 1)) * zc 0 ω 1 ^ j * Yt ω 1) =
      fun ω => (-1) ^ j * (GLw h j (Zt ω 1) * (fun y : ℝ => y) (Yt ω 1)) := by
    funext ω
    simp only [GLw, zc]
    have : ((Zt ω 1).toReal - 0) ^ j = (-1) ^ j * (-((Zt ω 1).toReal - 0)) ^ j := by
      rw [← mul_pow]; ring
    rw [this]; ring
  rw [e, integral_const_mul, integral_core (GLw h j) (measurable_GL h j) (GL_nonneg h j) (GL_bot h j)
    (GL_supp h hh hh' j) (fun y : ℝ => y) measurable_id (fun _ hy => hy)
    mY measurable_mY (fun z _ => mY_nonneg z) hmv_Y, left_int h hh j]
  have e2 : EqOn (fun z : ℝ => (1 + z / h) * (-z) ^ j * mY z)
      (fun z => qbar / 12 * ((1 + z / h) * (-z) ^ j)) (uIcc (-h) 0) := by
    intro z hz
    rw [uIcc_of_le (by linarith)] at hz
    simp only [mY]
    rw [max_eq_right hz.2, Real.zero_rpow (by norm_num)]
    ring
  rw [intervalIntegral.integral_congr e2, intervalIntegral.integral_const_mul, left_tri h hh j]
  field_simp
  ring
lemma pdf_qY2 (y : ℝ) : pdfY0 y * qY y ^ 2 = if 1 ≤ y then (5 / 4) * y ^ (-(5 : ℝ) / 4) else 0 := by
  rw [sq, ← mul_assoc, pdf_qY]
  by_cases h : 1 ≤ y
  · simp only [qY, if_pos h]
    rw [mul_assoc, ← Real.rpow_add (by linarith)]; norm_num
  · simp [h]
lemma integrable_pdf_qY2 : Integrable (fun y => pdfY0 y * qY y ^ 2) := by
  have : (fun y => pdfY0 y * qY y ^ 2) = (Ici (1:ℝ)).indicator (fun y => (5 / 4) * y ^ (-(5 : ℝ) / 4)) := by
    funext y; rw [pdf_qY2]; simp [Set.indicator, Set.mem_Ici]
  rw [this, integrable_indicator_iff measurableSet_Ici]
  exact (integrableOn_rpow_Ici _ (by norm_num)).const_mul _
lemma lint_f1_le (y : ℝ) : ∫⁻ z, ENNReal.ofReal (f1 y z) ≤ 1 := by
  have hk := (kZ0_markov 1).isProbabilityMeasure (fun _ : Fin 1 => ((⊥ : EReal), false, y))
  have h1 := hk.measure_univ
  have hf : Measurable (Function.uncurry fun (y z : ℝ) => ENNReal.ofReal (f1 y z)) :=
    ENNReal.measurable_ofReal.comp measurable_f1
  simp only [kZ0, Kernel.comap_apply, kZ1y, Kernel.add_apply, Measure.add_apply] at h1
  rw [Kernel.map_apply' _ measurable_coe_real_ereal _ MeasurableSet.univ, preimage_univ,
    Kernel.withDensity_apply' _ hf, Kernel.const_apply, Measure.restrict_univ] at h1
  rw [← h1]
  exact le_add_right (le_of_eq rfl)
theorem mom_Y1_sq : Integrable (fun ω => Yt ω 1 ^ 2) (law M0 0) := by
  have hm : Measurable (fun ω : ℕ → Obs => Yt ω 1 ^ 2) := measurable_Yt1.pow_const 2
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
  have hg : Measurable (Function.uncurry fun (_ : EReal) (y : ℝ) => ENNReal.ofReal (y ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)
  rw [lintegral_ZY1 (fun (_ : EReal) (y : ℝ) => ENNReal.ofReal (y ^ 2)) hg]
  have hle : ∀ y, (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (qY y ^ 2) +
      ∫⁻ z : ℝ, ENNReal.ofReal (f1 y z) * ENNReal.ofReal (qY y ^ 2) ≤
      2 * ENNReal.ofReal (qY y ^ 2) := by
    intro y
    have hmz : Measurable (fun z => ENNReal.ofReal (f1 y z)) :=
      ENNReal.measurable_ofReal.comp (measurable_f1.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_mul_const _ hmz]
    calc (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (qY y ^ 2) +
          (∫⁻ z : ℝ, ENNReal.ofReal (f1 y z)) * ENNReal.ofReal (qY y ^ 2)
        ≤ 1 * ENNReal.ofReal (qY y ^ 2) + 1 * ENNReal.ofReal (qY y ^ 2) := by
          gcongr
          · norm_num
          · exact lint_f1_le y
      _ = 2 * ENNReal.ofReal (qY y ^ 2) := by ring
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hq2 : Measurable (fun y => ENNReal.ofReal (qY y ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_qY.pow_const 2)
  rw [lintegral_const_mul _ hq2, lintegral_nu _ hq2]
  have : (fun y => ENNReal.ofReal (pdfY0 y) * ENNReal.ofReal (qY y ^ 2)) =
      fun y => ENNReal.ofReal (pdfY0 y * qY y ^ 2) := by
    funext y; rw [ENNReal.ofReal_mul (pdfY0_nonneg y)]
  rw [this]
  refine ENNReal.mul_lt_top (by norm_num) ?_
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
    mul_nonneg (pdfY0_nonneg y) (sq_nonneg _))).mp integrable_pdf_qY2.hasFiniteIntegral
def qf (A0 A1 A2 x y : ℝ) : ℝ := A0 * x ^ 2 + 2 * A1 * x * y + A2 * y ^ 2
lemma qf_mul (A0 A1 A2 x y : ℝ) :
    A0 * qf A0 A1 A2 x y = (A0 * x + A1 * y) ^ 2 + (A0 * A2 - A1 ^ 2) * y ^ 2 := by
  unfold qf; ring
lemma qf_nonneg (A0 A1 A2 x y : ℝ) (hA0 : 0 < A0) (hD : 0 < A0 * A2 - A1 ^ 2) :
    0 ≤ qf A0 A1 A2 x y := by
  have h : 0 ≤ A0 * qf A0 A1 A2 x y := by rw [qf_mul]; positivity
  by_contra hc
  rw [not_le] at hc
  linarith [mul_neg_of_pos_of_neg hA0 hc]
lemma qf_zero (A0 A1 A2 x y : ℝ) (hA0 : 0 < A0) (hD : 0 < A0 * A2 - A1 ^ 2)
    (h : qf A0 A1 A2 x y = 0) : x = 0 ∧ y = 0 := by
  have e := qf_mul A0 A1 A2 x y
  rw [h, mul_zero] at e
  have h1 : (A0 * A2 - A1 ^ 2) * y ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (A0 * x + A1 * y)]) (mul_nonneg hD.le (sq_nonneg y))
  have hy : y = 0 := by
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hD.ne'
    · exact pow_eq_zero_iff (by norm_num) |>.mp h2
  subst hy
  have h3 : (A0 * x) ^ 2 = 0 := by linarith
  have h4 : A0 * x = 0 := pow_eq_zero_iff (by norm_num) |>.mp h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd h5 hA0.ne'
  · exact ⟨h5, rfl⟩
lemma quad2_eq (A0 A1 A2 B0 B1 a b : ℝ) (hD : A0 * A2 - A1 ^ 2 ≠ 0) :
    quad2 A0 A1 A2 B0 B1 a b =
      quad2 A0 A1 A2 B0 B1 ((A2 * B0 - A1 * B1) / (A0 * A2 - A1 ^ 2))
        ((A0 * B1 - A1 * B0) / (A0 * A2 - A1 ^ 2)) +
      qf A0 A1 A2 (a - (A2 * B0 - A1 * B1) / (A0 * A2 - A1 ^ 2))
        (b - (A0 * B1 - A1 * B0) / (A0 * A2 - A1 ^ 2)) := by
  unfold quad2 qf
  field_simp
  ring
theorem twoSided_tau (F : LLRParam 1 → ℝ) (C0 : ℝ)
    (A0 A1 A2 B0 B1 A0' A1' A2' B0' B1' : ℝ)
    (hA0 : 0 < A0) (hD : 0 < A0 * A2 - A1 ^ 2) (hA0' : 0 < A0') (hD' : 0 < A0' * A2' - A1' ^ 2)
    (hF : ∀ θ : LLRParam 1, F θ = C0 +
      quad2 A0 A1 A2 B0 B1 (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2) +
      quad2 A0' A1' A2' B0' B1' (θ.2.1 1) θ.2.2.1) :
    (selParam (minNormArgmin F)).1 =
      (A2 * B0 - A1 * B1) / (A0 * A2 - A1 ^ 2) - (A2' * B0' - A1' * B1') / (A0' * A2' - A1' ^ 2) := by
  set D := A0 * A2 - A1 ^ 2 with hDdef
  set D' := A0' * A2' - A1' ^ 2 with hD'def
  set a := (A2 * B0 - A1 * B1) / D
  set b := (A0 * B1 - A1 * B0) / D
  set a' := (A2' * B0' - A1' * B1') / D'
  set b' := (A0' * B1' - A1' * B0') / D'
  set m0 := C0 + quad2 A0 A1 A2 B0 B1 a b + quad2 A0' A1' A2' B0' B1' a' b'
  have hval : ∀ θ : LLRParam 1, F θ = m0 +
      qf A0 A1 A2 (θ.2.1 1 + θ.1 - a) (θ.2.2.1 + θ.2.2.2 - b) +
      qf A0' A1' A2' (θ.2.1 1 - a') (θ.2.2.1 - b') := by
    intro θ
    rw [hF θ, quad2_eq A0 A1 A2 B0 B1 _ _ hD.ne', quad2_eq A0' A1' A2' B0' B1' _ _ hD'.ne']
    ring
  have hmin : ∀ θ : LLRParam 1, m0 ≤ F θ := by
    intro θ
    rw [hval θ]
    linarith [qf_nonneg A0 A1 A2 (θ.2.1 1 + θ.1 - a) (θ.2.2.1 + θ.2.2.2 - b) hA0 hD,
      qf_nonneg A0' A1' A2' (θ.2.1 1 - a') (θ.2.2.1 - b') hA0' hD']
  let θs : LLRParam 1 := (a - a', ![0, a'], b', b - b')
  have hθs : F θs = m0 := by
    rw [hval θs]
    simp only [θs, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [qf]
  have hchar : ∀ θ : LLRParam 1, IsMinOf F θ →
      θ.1 = a - a' ∧ θ.2.1 1 = a' ∧ θ.2.2.1 = b' ∧ θ.2.2.2 = b - b' := by
    intro θ hθ
    have h1 := hθ θs
    rw [hθs, hval θ] at h1
    have q1 := qf_nonneg A0 A1 A2 (θ.2.1 1 + θ.1 - a) (θ.2.2.1 + θ.2.2.2 - b) hA0 hD
    have q2 := qf_nonneg A0' A1' A2' (θ.2.1 1 - a') (θ.2.2.1 - b') hA0' hD'
    obtain ⟨x1, y1⟩ := qf_zero A0 A1 A2 _ _ hA0 hD (by linarith)
    obtain ⟨x2, y2⟩ := qf_zero A0' A1' A2' _ _ hA0' hD' (by linarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hS : θs ∈ minNormArgmin F := by
    refine ⟨fun θ' => hθs ▸ hmin θ', fun θ' hθ' => ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := hchar θ' hθ'
    simp only [sqNorm, θs]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, e1, e2, e3, e4]
    simp
    nlinarith [sq_nonneg (θ'.2.1 0)]
  have hne : (minNormArgmin F).Nonempty := ⟨θs, hS⟩
  unfold selParam
  rw [dif_pos hne]
  exact (hchar _ hne.some_mem.1).1
section popTau
variable {Ω : Type*} [MeasurableSpace Ω]
lemma integrable_quad2 {μ : Measure Ω} (g0 g1 g2 y0 y1 : Ω → ℝ) (h0 : Integrable g0 μ)
    (h1 : Integrable g1 μ) (h2 : Integrable g2 μ) (h3 : Integrable y0 μ) (h4 : Integrable y1 μ)
    (a b : ℝ) : Integrable (fun ω => quad2 (g0 ω) (g1 ω) (g2 ω) (y0 ω) (y1 ω) a b) μ := by
  unfold quad2
  exact ((((h0.mul_const _).add (((h1.const_mul 2).mul_const a).mul_const b)).add
    (h2.mul_const _)).sub ((h3.const_mul 2).mul_const a)).sub ((h4.const_mul 2).mul_const b)
lemma integral_quad2 {μ : Measure Ω} (g0 g1 g2 y0 y1 : Ω → ℝ) (h0 : Integrable g0 μ)
    (h1 : Integrable g1 μ) (h2 : Integrable g2 μ) (h3 : Integrable y0 μ) (h4 : Integrable y1 μ)
    (a b : ℝ) : ∫ ω, quad2 (g0 ω) (g1 ω) (g2 ω) (y0 ω) (y1 ω) a b ∂μ =
      quad2 (∫ ω, g0 ω ∂μ) (∫ ω, g1 ω ∂μ) (∫ ω, g2 ω ∂μ) (∫ ω, y0 ω ∂μ) (∫ ω, y1 ω ∂μ) a b := by
  unfold quad2
  have i0 := h0.mul_const (a ^ 2)
  have i1 := ((h1.const_mul 2).mul_const a).mul_const b
  have i2 := h2.mul_const (b ^ 2)
  have i3 := (h3.const_mul 2).mul_const a
  have i4 := (h4.const_mul 2).mul_const b
  have j1 : Integrable (fun ω => g0 ω * a ^ 2 + 2 * g1 ω * a * b) μ := i0.add i1
  have j2 : Integrable (fun ω => g0 ω * a ^ 2 + 2 * g1 ω * a * b + g2 ω * b ^ 2) μ := j1.add i2
  have j3 : Integrable (fun ω => g0 ω * a ^ 2 + 2 * g1 ω * a * b + g2 ω * b ^ 2 -
    2 * y0 ω * a) μ := j2.sub i3
  rw [integral_sub j3 i4, integral_sub j2 i3, integral_add j1 i2, integral_add i0 i1]
  simp only [integral_mul_const, integral_const_mul]
end popTau
def gR (h : ℝ) (j : ℕ) (ω : ℕ → Obs) : ℝ := kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1) * zc 0 ω 1 ^ j
def gL (h : ℝ) (j : ℕ) (ω : ℕ → Obs) : ℝ :=
  kw K0 h 0 (Zt ω 1) * (1 - indGe 0 (Zt ω 1)) * zc 0 ω 1 ^ j
def yR (h : ℝ) (j : ℕ) (ω : ℕ → Obs) : ℝ := gR h j ω * Yt ω 1
def yL (h : ℝ) (j : ℕ) (ω : ℕ → Obs) : ℝ := gL h j ω * Yt ω 1
def cY (h : ℝ) (ω : ℕ → Obs) : ℝ := kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2
lemma kw_le_one (h : ℝ) (z : EReal) : kw K0 h 0 z ≤ 1 := by
  unfold kw K0; split_ifs
  · norm_num
  · exact max_le (by norm_num) (by linarith [abs_nonneg (|z.toReal - 0| / h)])
lemma kw_pow_le (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (j : ℕ) (z : EReal) :
    |kw K0 h 0 z * (z.toReal - 0) ^ j| ≤ 1 := by
  by_cases hk : kw K0 h 0 z = 0
  · rw [hk, zero_mul, abs_zero]; norm_num
  have hb : z ≠ ⊥ := fun hb => hk (by rw [hb, kw_bot])
  have hlt : |z.toReal| < h := by
    by_contra hc
    rw [not_lt] at hc
    apply hk
    simp only [kw, K0, hb, if_false, sub_zero]
    apply max_eq_left
    rw [abs_div, abs_abs, abs_of_pos hh, sub_nonpos, le_div_iff₀ hh]
    linarith
  rw [abs_mul, abs_of_nonneg (kw_nonneg h z), sub_zero, abs_pow]
  calc kw K0 h 0 z * |z.toReal| ^ j ≤ 1 * 1 :=
        mul_le_mul (kw_le_one h z) (pow_le_one₀ (abs_nonneg _) (by linarith)) (by positivity)
          (by norm_num)
    _ = 1 := by norm_num
lemma measurable_zc1 : Measurable (fun ω : ℕ → Obs => zc 0 ω 1) :=
  (measurable_ereal_toReal.comp measurable_Zt1).sub_const _
lemma integrable_Y1 : Integrable (fun ω => Yt ω 1) (law M0 0) := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add mom_Y1_sq)
    measurable_Yt1.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  show |Yt ω 1| ≤ 1 + Yt ω 1 ^ 2
  nlinarith [abs_nonneg (Yt ω 1), sq_abs (Yt ω 1), sq_nonneg (|Yt ω 1| - 1)]
lemma indGe_cases (z : EReal) : indGe 0 z = 0 ∨ indGe 0 z = 1 := by
  unfold indGe; split_ifs <;> simp
lemma abs_indGe_le (z : EReal) : |indGe 0 z| ≤ 1 := by
  rcases indGe_cases z with h | h <;> rw [h] <;> norm_num
lemma abs_one_sub_indGe_le (z : EReal) : |1 - indGe 0 z| ≤ 1 := by
  rcases indGe_cases z with h | h <;> rw [h] <;> norm_num
lemma abs_gR_le (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (j : ℕ) (ω : ℕ → Obs) : |gR h j ω| ≤ 1 := by
  unfold gR zc
  rw [show kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1) * ((Zt ω 1).toReal - 0) ^ j =
    indGe 0 (Zt ω 1) * (kw K0 h 0 (Zt ω 1) * ((Zt ω 1).toReal - 0) ^ j) by ring, abs_mul]
  calc |indGe 0 (Zt ω 1)| * |kw K0 h 0 (Zt ω 1) * ((Zt ω 1).toReal - 0) ^ j| ≤ 1 * 1 :=
        mul_le_mul (abs_indGe_le _) (kw_pow_le h hh hh1 j _) (abs_nonneg _) (by norm_num)
    _ = 1 := by norm_num
lemma abs_gL_le (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (j : ℕ) (ω : ℕ → Obs) : |gL h j ω| ≤ 1 := by
  unfold gL zc
  rw [show kw K0 h 0 (Zt ω 1) * (1 - indGe 0 (Zt ω 1)) * ((Zt ω 1).toReal - 0) ^ j =
    (1 - indGe 0 (Zt ω 1)) * (kw K0 h 0 (Zt ω 1) * ((Zt ω 1).toReal - 0) ^ j) by ring, abs_mul]
  calc |1 - indGe 0 (Zt ω 1)| * |kw K0 h 0 (Zt ω 1) * ((Zt ω 1).toReal - 0) ^ j| ≤ 1 * 1 :=
        mul_le_mul (abs_one_sub_indGe_le _) (kw_pow_le h hh hh1 j _) (abs_nonneg _) (by norm_num)
    _ = 1 := by norm_num
lemma measurable_gR (h : ℝ) (j : ℕ) : Measurable (gR h j) :=
  (((measurable_kw h).comp measurable_Zt1).mul (measurable_indGe.comp measurable_Zt1)).mul
    (measurable_zc1.pow_const j)
lemma measurable_gL (h : ℝ) (j : ℕ) : Measurable (gL h j) :=
  (((measurable_kw h).comp measurable_Zt1).mul
    (measurable_const.sub (measurable_indGe.comp measurable_Zt1))).mul
    (measurable_zc1.pow_const j)
lemma integrable_gR (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (j : ℕ) : Integrable (gR h j) (law M0 0) :=
  Integrable.mono' (integrable_const (1:ℝ)) (measurable_gR h j).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_gR_le h hh hh1 j ω)
lemma integrable_gL (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (j : ℕ) : Integrable (gL h j) (law M0 0) :=
  Integrable.mono' (integrable_const (1:ℝ)) (measurable_gL h j).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_gL_le h hh hh1 j ω)
lemma integrable_yR (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (j : ℕ) : Integrable (yR h j) (law M0 0) :=
  Integrable.mono' integrable_Y1.abs ((measurable_gR h j).mul measurable_Yt1).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, yR, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_gR_le h hh hh1 j ω))
lemma integrable_yL (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (j : ℕ) : Integrable (yL h j) (law M0 0) :=
  Integrable.mono' integrable_Y1.abs ((measurable_gL h j).mul measurable_Yt1).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, yL, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_gL_le h hh hh1 j ω))
lemma integrable_cY (h : ℝ) : Integrable (cY h) (law M0 0) :=
  Integrable.mono' mom_Y1_sq (((measurable_kw h).comp measurable_Zt1).mul
    (measurable_Yt1.pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, cY, abs_mul, abs_of_nonneg (sq_nonneg (Yt ω 1))]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by rw [abs_of_nonneg (kw_nonneg h _)]; exact kw_le_one h _))
lemma Gam_Y1 (ω : ℕ → Obs) : Gam 1 1 .Y ω 1 = Yt ω 1 := by
  simp [Gam, Resp.at]
lemma popObj_pt (h : ℝ) (θ : LLRParam 1) (ω : ℕ → Obs) (hZ0 : Zt ω 0 = ⊥)
    (hA : At ω 1 = indGe 0 (Zt ω 1)) :
    (∑ t : Fin (1 + 1), (1:ℝ) ^ (t : ℕ) * kw K0 h 0 (Zt ω t) * llrResid 1 0 1 .Y ω t θ ^ 2) =
      cY h ω + quad2 (gR h 0 ω) (gR h 1 ω) (gR h 2 ω) (yR h 0 ω) (yR h 1 ω)
        (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2) +
      quad2 (gL h 0 ω) (gL h 1 ω) (gL h 2 ω) (yL h 0 ω) (yL h 1 ω) (θ.2.1 1) θ.2.2.1 := by
  rw [Fin.sum_univ_two]
  have e0 : ((0 : Fin (1 + 1)) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin (1 + 1)) : ℕ) = 1 := rfl
  simp only [e0, e1, hZ0, kw_bot, mul_zero, zero_mul, zero_add, pow_zero, one_mul, pow_one]
  unfold llrResid
  rw [e1, Gam_Y1, hA]
  simp only [cY, gR, gL, yR, yL, quad2]
  rcases indGe_cases (Zt ω 1) with hi | hi <;> rw [hi] <;> ring
theorem cx_popTau (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    popTau M0 1 0 K0 h 1 .Y = -(2 / 21) * Iphi * h ^ ((3 : ℝ) / 2) := by
  have hh1 : h ≤ 1 := by linarith
  have hF : ∀ θ : LLRParam 1, popObj M0 1 0 K0 h 1 .Y θ =
      (∫ ω, cY h ω ∂(law M0 0)) +
      quad2 (∫ ω, gR h 0 ω ∂(law M0 0)) (∫ ω, gR h 1 ω ∂(law M0 0)) (∫ ω, gR h 2 ω ∂(law M0 0))
        (∫ ω, yR h 0 ω ∂(law M0 0)) (∫ ω, yR h 1 ω ∂(law M0 0))
        (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2) +
      quad2 (∫ ω, gL h 0 ω ∂(law M0 0)) (∫ ω, gL h 1 ω ∂(law M0 0)) (∫ ω, gL h 2 ω ∂(law M0 0))
        (∫ ω, yL h 0 ω ∂(law M0 0)) (∫ ω, yL h 1 ω ∂(law M0 0)) (θ.2.1 1) θ.2.2.1 := by
    intro θ
    unfold popObj
    have hae : ∀ᵐ ω ∂(law M0 0),
        (∑ t : Fin (1 + 1), (1:ℝ) ^ (t : ℕ) * kw K0 h 0 (Zt ω t) * llrResid 1 0 1 .Y ω t θ ^ 2) =
        cY h ω + quad2 (gR h 0 ω) (gR h 1 ω) (gR h 2 ω) (yR h 0 ω) (yR h 1 ω)
          (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2) +
        quad2 (gL h 0 ω) (gL h 1 ω) (gL h 2 ω) (yL h 0 ω) (yL h 1 ω) (θ.2.1 1) θ.2.2.1 := by
      filter_upwards [ae_Z0_bot, ae_At_eq] with ω h0 hA using popObj_pt h θ ω h0 (hA 1)
    have iR := integrable_quad2 _ _ _ _ _ (integrable_gR h hh hh1 0) (integrable_gR h hh hh1 1)
      (integrable_gR h hh hh1 2) (integrable_yR h hh hh1 0) (integrable_yR h hh hh1 1)
      (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2)
    have iL := integrable_quad2 _ _ _ _ _ (integrable_gL h hh hh1 0) (integrable_gL h hh hh1 1)
      (integrable_gL h hh hh1 2) (integrable_yL h hh hh1 0) (integrable_yL h hh hh1 1)
      (θ.2.1 1) θ.2.2.1
    have icR : Integrable (fun ω => cY h ω + quad2 (gR h 0 ω) (gR h 1 ω) (gR h 2 ω) (yR h 0 ω)
        (yR h 1 ω) (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2)) (law M0 0) := (integrable_cY h).add iR
    rw [integral_congr_ae hae, integral_add icR iL,
      integral_add (integrable_cY h) iR,
      integral_quad2 _ _ _ _ _ (integrable_gR h hh hh1 0) (integrable_gR h hh hh1 1)
        (integrable_gR h hh hh1 2) (integrable_yR h hh hh1 0) (integrable_yR h hh hh1 1),
      integral_quad2 _ _ _ _ _ (integrable_gL h hh hh1 0) (integrable_gL h hh hh1 1)
        (integrable_gL h hh hh1 2) (integrable_yL h hh hh1 0) (integrable_yL h hh hh1 1)]
  have v0 : ∫ ω, gR h 0 ω ∂(law M0 0) = h / 24 := by
    rw [show (∫ ω, gR h 0 ω ∂(law M0 0)) = _ from mom_run_right h hh hh' 0]; push_cast; ring
  have v1 : ∫ ω, gR h 1 ω ∂(law M0 0) = h ^ 2 / 72 := by
    rw [show (∫ ω, gR h 1 ω ∂(law M0 0)) = _ from mom_run_right h hh hh' 1]; push_cast; ring
  have v2 : ∫ ω, gR h 2 ω ∂(law M0 0) = h ^ 3 / 144 := by
    rw [show (∫ ω, gR h 2 ω ∂(law M0 0)) = _ from mom_run_right h hh hh' 2]; push_cast; ring
  have w0 : ∫ ω, gL h 0 ω ∂(law M0 0) = h / 24 := by
    rw [show (∫ ω, gL h 0 ω ∂(law M0 0)) = _ from mom_run_left h hh hh' 0]; push_cast; ring
  have w1 : ∫ ω, gL h 1 ω ∂(law M0 0) = -(h ^ 2 / 72) := by
    rw [show (∫ ω, gL h 1 ω ∂(law M0 0)) = _ from mom_run_left h hh hh' 1]; push_cast; ring
  have w2 : ∫ ω, gL h 2 ω ∂(law M0 0) = h ^ 3 / 144 := by
    rw [show (∫ ω, gL h 2 ω ∂(law M0 0)) = _ from mom_run_left h hh hh' 2]; push_cast; ring
  set s := h ^ ((3 : ℝ) / 2) with hs
  have u0 : ∫ ω, yR h 0 ω ∂(law M0 0) = h * (qbar / 24 + 5 / 48 * Iphi * s * (4 / 35)) := by
    rw [show (∫ ω, yR h 0 ω ∂(law M0 0)) = _ from mom_resp_right h hh hh' 0]; push_cast; ring
  have u1 : ∫ ω, yR h 1 ω ∂(law M0 0) = h ^ 2 * (qbar / 72 + 5 / 48 * Iphi * s * (4 / 63)) := by
    rw [show (∫ ω, yR h 1 ω ∂(law M0 0)) = _ from mom_resp_right h hh hh' 1]; push_cast; ring
  have z0 : ∫ ω, yL h 0 ω ∂(law M0 0) = h * qbar / 24 := by
    rw [show (∫ ω, yL h 0 ω ∂(law M0 0)) = _ from mom_resp_left h hh hh' 0]; push_cast; ring
  have z1 : ∫ ω, yL h 1 ω ∂(law M0 0) = -(h ^ 2 * qbar / 72) := by
    rw [show (∫ ω, yL h 1 ω ∂(law M0 0)) = _ from mom_resp_left h hh hh' 1]; push_cast; ring
  have hD : 0 < (h / 24) * (h ^ 3 / 144) - (h ^ 2 / 72) ^ 2 := by
    have : (h / 24) * (h ^ 3 / 144) - (h ^ 2 / 72) ^ 2 = h ^ 4 / 10368 := by ring
    rw [this]; positivity
  have hD' : 0 < (h / 24) * (h ^ 3 / 144) - (-(h ^ 2 / 72)) ^ 2 := by
    have : (h / 24) * (h ^ 3 / 144) - (-(h ^ 2 / 72)) ^ 2 = h ^ 4 / 10368 := by ring
    rw [this]; positivity
  rw [v0, v1, v2, u0, u1, w0, w1, w2, z0, z1] at hF
  unfold popTau
  rw [twoSided_tau _ _ _ _ _ _ _ _ _ _ _ _ (by positivity) hD (by positivity) hD' hF]
  have h4 : h ^ 4 ≠ 0 := by positivity
  field_simp
  ring
theorem cx_second_order_bias_false :
    ¬ (∀ (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
      (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ),
      Thm5PopConditions M T γ c f K h Tn → ∀ R : Resp,
      (fun n => popTau M γ c K (h n) (Tn n) R - tauR M T γ c f R -
        h n ^ 2 / 2 * xi1 K * dmu2 M T γ c f R) =o[atTop] (fun n => h n ^ 2)) := by
  intro H
  have H1 := H M0 1 1 0 f0 K0 h0 Tn0 cx_cond.1 .Y
  simp only [cx_tauR_Y, cx_dmu2_Y, sub_zero, mul_zero] at H1
  have hpos : ∀ n, 0 < h0 n := fun n => Real.rpow_pos_of_pos (by positivity) _
  have htend : Tendsto h0 atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 / 5 by norm_num)).comp h1
    refine h2.congr (fun n => ?_)
    simp only [Function.comp, h0]
    congr 1
    ring
  have hev : ∀ᶠ n in atTop, h0 n < 1 / 4 := htend.eventually (gt_mem_nhds (by norm_num))
  have hIp := Iphi_pos
  have hb := H1.bound (show 0 < Iphi / 21 by positivity)
  obtain ⟨n, hn1, hn2⟩ := (hev.and hb).exists
  rw [show Tn0 n = 1 from rfl, cx_popTau (h0 n) (hpos n) hn1.le] at hn2
  have hx := hpos n
  have hs : 0 < h0 n ^ ((3:ℝ) / 2) := Real.rpow_pos_of_pos hx _
  have hneg : -(2 / 21) * Iphi * h0 n ^ ((3 : ℝ) / 2) < 0 := by
    have := mul_pos hIp hs; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hx 2), abs_of_neg hneg] at hn2
  have hle : h0 n ^ 2 ≤ h0 n ^ ((3:ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx (by linarith) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt (show 0 < Iphi / 21 by positivity)),
    mul_pos hIp hs]
end C
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
theorem mom_run_right : type_of% @C.mom_run_right := @C.mom_run_right
theorem mom_run_left : type_of% @C.mom_run_left := @C.mom_run_left
theorem mom_resp_right : type_of% @C.mom_resp_right := @C.mom_resp_right
theorem mom_resp_left : type_of% @C.mom_resp_left := @C.mom_resp_left
theorem mom_Y1_sq : type_of% @C.mom_Y1_sq := @C.mom_Y1_sq
theorem Iphi_pos : type_of% @C.Iphi_pos := @C.Iphi_pos
theorem twoSided_tau : type_of% @C.twoSided_tau := @C.twoSided_tau
theorem cx_popTau : type_of% @C.cx_popTau := @C.cx_popTau
theorem cx_second_order_bias_false : type_of% @C.cx_second_order_bias_false := @C.cx_second_order_bias_false
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
namespace D
def sideF (side : Bool) (ω : ℕ → Obs) : ℝ :=
  if side then indGe 0 (Zt ω 1) else 1 - indGe 0 (Zt ω 1)
def gS (side : Bool) (j : ℕ) (h : ℝ) (ω : ℕ → Obs) : ℝ :=
  kw K0 h 0 (Zt ω 1) * sideF side ω * zc 0 ω 1 ^ j / h ^ (j + 1)
def gG (side : Bool) (j : ℕ) (h : ℝ) (R : Resp) (ω : ℕ → Obs) : ℝ :=
  kw K0 h 0 (Zt ω 1) * sideF side ω * zc 0 ω 1 ^ j * R.at ω 1 / h ^ (j + 1)
def avg {n : ℕ} (g : (ℕ → Obs) → ℝ) (D : Sample n) : ℝ := (1 / (n : ℝ)) * ∑ i, g (D i)
def Good (ω : ℕ → Obs) : Prop := Zt ω 0 = ⊥ ∧ At ω 1 = indGe 0 (Zt ω 1)
lemma avg_add {n : ℕ} (u v : (ℕ → Obs) → ℝ) (D : Sample n) :
    avg (fun ω => u ω + v ω) D = avg u D + avg v D := by
  simp only [avg, Finset.sum_add_distrib, mul_add]
lemma quad2_eq (A0 A1 A2 B0 B1 a b : ℝ) : quad2 A0 A1 A2 B0 B1 a b =
    A0 * a ^ 2 + A1 * (2 * a * b) + A2 * b ^ 2 + B0 * (-2 * a) + B1 * (-2 * b) := by
  unfold quad2; ring
lemma avg_quad2 {n : ℕ} (u0 u1 u2 v0 v1 : (ℕ → Obs) → ℝ) (a b : ℝ) (D : Sample n) :
    avg (fun ω => quad2 (u0 ω) (u1 ω) (u2 ω) (v0 ω) (v1 ω) a b) D =
      quad2 (avg u0 D) (avg u1 D) (avg u2 D) (avg v0 D) (avg v1 D) a b := by
  simp only [quad2_eq, avg, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring
lemma indGe_cases (z : EReal) : indGe 0 z = 0 ∨ indGe 0 z = 1 := by
  unfold indGe; split_ifs <;> simp
lemma kw_bot (h : ℝ) : kw K0 h 0 ⊥ = 0 := by simp [kw]
lemma Gam_one (R : Resp) (ω : ℕ → Obs) : Gam 1 1 R ω 1 = R.at ω 1 := by
  simp [Gam]
lemma point_decomp (h : ℝ) (hh : 0 < h) (R : Resp) (ω : ℕ → Obs) (hω : Good ω)
    (θ : LLRParam 1) :
    ∑ t : Fin (1 + 1), (1 : ℝ) ^ (t : ℕ) * kw K0 h 0 (Zt ω t) * llrResid 1 0 1 R ω t θ ^ 2 =
      kw K0 h 0 (Zt ω 1) * (R.at ω 1) ^ 2 +
      quad2 (h * gS true 0 h ω) (h ^ 2 * gS true 1 h ω) (h ^ 3 * gS true 2 h ω)
        (h * gG true 0 h R ω) (h ^ 2 * gG true 1 h R ω) (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2) +
      quad2 (h * gS false 0 h ω) (h ^ 2 * gS false 1 h ω) (h ^ 3 * gS false 2 h ω)
        (h * gG false 0 h R ω) (h ^ 2 * gG false 1 h R ω) (θ.2.1 1) θ.2.2.1 := by
  obtain ⟨h0, h1⟩ := hω
  rw [Fin.sum_univ_two]
  have e0 : ((0 : Fin (1 + 1)) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin (1 + 1)) : ℕ) = 1 := rfl
  simp only [e0, e1, pow_zero, one_mul, h0, kw_bot, zero_mul, zero_add]
  simp only [llrResid, Gam_one, e1, h1, gS, gG, sideF, if_true, Bool.false_eq_true, if_false]
  have hh' : h ≠ 0 := hh.ne'
  rcases indGe_cases (Zt ω 1) with hr | hr <;> rw [hr] <;> unfold quad2 <;> field_simp <;> ring
lemma avg_const_mul {n : ℕ} (c : ℝ) (u : (ℕ → Obs) → ℝ) (D : Sample n) :
    avg (fun ω => c * u ω) D = c * avg u D := by
  simp only [avg, ← Finset.mul_sum]; ring
lemma decomp {n : ℕ} (h : ℝ) (hh : 0 < h) (R : Resp) (D : Sample n) (hD : ∀ i, Good (D i))
    (θ : LLRParam 1) :
    llrObj 1 0 K0 h 1 R D θ =
      avg (fun ω => kw K0 h 0 (Zt ω 1) * (R.at ω 1) ^ 2) D +
      quad2 (h * avg (gS true 0 h) D) (h ^ 2 * avg (gS true 1 h) D) (h ^ 3 * avg (gS true 2 h) D)
        (h * avg (gG true 0 h R) D) (h ^ 2 * avg (gG true 1 h R) D)
        (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2) +
      quad2 (h * avg (gS false 0 h) D) (h ^ 2 * avg (gS false 1 h) D)
        (h ^ 3 * avg (gS false 2 h) D)
        (h * avg (gG false 0 h R) D) (h ^ 2 * avg (gG false 1 h R) D) (θ.2.1 1) θ.2.2.1 := by
  have : llrObj 1 0 K0 h 1 R D θ = avg (fun ω =>
      kw K0 h 0 (Zt ω 1) * (R.at ω 1) ^ 2 +
      quad2 (h * gS true 0 h ω) (h ^ 2 * gS true 1 h ω) (h ^ 3 * gS true 2 h ω)
        (h * gG true 0 h R ω) (h ^ 2 * gG true 1 h R ω) (θ.2.1 1 + θ.1) (θ.2.2.1 + θ.2.2.2) +
      quad2 (h * gS false 0 h ω) (h ^ 2 * gS false 1 h ω) (h ^ 3 * gS false 2 h ω)
        (h * gG false 0 h R ω) (h ^ 2 * gG false 1 h R ω) (θ.2.1 1) θ.2.2.1) D := by
    unfold llrObj avg
    congr 1
    exact Finset.sum_congr rfl (fun i _ => point_decomp h hh R (D i) (hD i) θ)
  rw [this, avg_add, avg_add, avg_quad2, avg_quad2]
  simp only [avg_const_mul]
def icpt (s0 s1 s2 t0 t1 : ℝ) : ℝ := (s2 * t0 - s1 * t1) / (s0 * s2 - s1 ^ 2)
def NonDeg {n : ℕ} (side : Bool) (h : ℝ) (D : Sample n) : Prop :=
  0 < avg (gS side 0 h) D ∧
    0 < avg (gS side 0 h) D * avg (gS side 2 h) D - avg (gS side 1 h) D ^ 2
lemma tauHat_eq {n : ℕ} (h : ℝ) (hh : 0 < h) (R : Resp) (D : Sample n) (hD : ∀ i, Good (D i))
    (hR : NonDeg true h D) (hL : NonDeg false h D) :
    tauHat 1 0 K0 h 1 R D =
      icpt (avg (gS true 0 h) D) (avg (gS true 1 h) D) (avg (gS true 2 h) D)
        (avg (gG true 0 h R) D) (avg (gG true 1 h R) D) -
      icpt (avg (gS false 0 h) D) (avg (gS false 1 h) D) (avg (gS false 2 h) D)
        (avg (gG false 0 h R) D) (avg (gG false 1 h R) D) := by
  obtain ⟨hr0, hrD⟩ := hR
  obtain ⟨hl0, hlD⟩ := hL
  have h4 : 0 < h ^ 4 := by positivity
  unfold tauHat llrFit
  rw [twoSided_tau (llrObj 1 0 K0 h 1 R D) _ _ _ _ _ _ _ _ _ _ _ (by positivity)
    (by nlinarith [mul_pos h4 hrD]) (by positivity) (by nlinarith [mul_pos h4 hlD])
    (decomp h hh R D hD)]
  unfold icpt
  have hh' : h ≠ 0 := hh.ne'
  congr 1
  · rw [div_eq_div_iff (by nlinarith [mul_pos h4 hrD]) hrD.ne']; ring
  · rw [div_eq_div_iff (by nlinarith [mul_pos h4 hlD]) hlD.ne']; ring
lemma gG_A_true {h : ℝ} (j : ℕ) (ω : ℕ → Obs) (hω : Good ω) :
    gG true j h .A ω = gS true j h ω := by
  obtain ⟨-, h1⟩ := hω
  simp only [gG, gS, sideF, if_true, Resp.at, h1]
  rcases indGe_cases (Zt ω 1) with hr | hr <;> rw [hr] <;> ring
lemma gG_A_false {h : ℝ} (j : ℕ) (ω : ℕ → Obs) (hω : Good ω) :
    gG false j h .A ω = 0 := by
  obtain ⟨-, h1⟩ := hω
  simp only [gG, sideF, Bool.false_eq_true, if_false, Resp.at, h1]
  rcases indGe_cases (Zt ω 1) with hr | hr <;> rw [hr] <;> ring
lemma avg_congr_good {n : ℕ} (u v : (ℕ → Obs) → ℝ) (D : Sample n) (hD : ∀ i, Good (D i))
    (huv : ∀ ω, Good ω → u ω = v ω) : avg u D = avg v D := by
  unfold avg; congr 1; exact Finset.sum_congr rfl (fun i _ => huv _ (hD i))
lemma tauHat_A {n : ℕ} (h : ℝ) (hh : 0 < h) (D : Sample n) (hD : ∀ i, Good (D i))
    (hR : NonDeg true h D) (hL : NonDeg false h D) : tauHat 1 0 K0 h 1 .A D = 1 := by
  rw [tauHat_eq h hh .A D hD hR hL]
  rw [avg_congr_good _ _ D hD (gG_A_true 0), avg_congr_good _ _ D hD (gG_A_true 1),
    avg_congr_good _ _ D hD (gG_A_false 0), avg_congr_good _ _ D hD (gG_A_false 1)]
  have h0 : avg (fun _ : ℕ → Obs => (0 : ℝ)) D = 0 := by simp [avg]
  rw [h0]
  unfold icpt
  have := hR.2
  rw [show avg (gS true 2 h) D * avg (gS true 0 h) D - avg (gS true 1 h) D * avg (gS true 1 h) D
    = avg (gS true 0 h) D * avg (gS true 2 h) D - avg (gS true 1 h) D ^ 2 by ring,
    div_self this.ne']
  simp
lemma ratio_close (N D Nh Dh e1 e2 : ℝ) (hD : 0 < D) (h1 : |Nh - N| ≤ e1) (h2 : |Dh - D| ≤ e2)
    (he2 : e2 ≤ D / 2) : |Nh / Dh - N / D| ≤ 2 * (e1 * D + |N| * e2) / D ^ 2 := by
  have hDh : D / 2 ≤ Dh := by have := (abs_le.1 h2).1; linarith
  have hDh0 : 0 < Dh := by linarith
  rw [div_sub_div _ _ hDh0.ne' hD.ne', abs_div, abs_of_pos (mul_pos hDh0 hD)]
  have hnum : |Nh * D - Dh * N| ≤ e1 * D + |N| * e2 := by
    have : Nh * D - Dh * N = (Nh - N) * D - N * (Dh - D) := by ring
    rw [this]
    calc |(Nh - N) * D - N * (Dh - D)| ≤ |(Nh - N) * D| + |N * (Dh - D)| := abs_sub _ _
      _ = |Nh - N| * D + |N| * |Dh - D| := by rw [abs_mul, abs_mul, abs_of_pos hD]
      _ ≤ e1 * D + |N| * e2 := by
          gcongr
  have hden : D ^ 2 / 2 ≤ Dh * D := by nlinarith
  have hnn : 0 ≤ e1 * D + |N| * e2 := le_trans (abs_nonneg _) hnum
  calc |Nh * D - Dh * N| / (Dh * D) ≤ (e1 * D + |N| * e2) / (Dh * D) := by gcongr
    _ ≤ (e1 * D + |N| * e2) / (D ^ 2 / 2) := by gcongr
    _ = 2 * (e1 * D + |N| * e2) / D ^ 2 := by field_simp
lemma prod_close (a b s t δ1 δ2 Bb Bs : ℝ) (h1 : |a - s| ≤ δ1) (h2 : |b - t| ≤ δ2)
    (hb : |b| ≤ Bb) (hs : |s| ≤ Bs) : |a * b - s * t| ≤ δ1 * Bb + Bs * δ2 := by
  have : a * b - s * t = (a - s) * b + s * (b - t) := by ring
  rw [this]
  calc |(a - s) * b + s * (b - t)| ≤ |(a - s) * b| + |s * (b - t)| := abs_add_le _ _
    _ = |a - s| * |b| + |s| * |b - t| := by rw [abs_mul, abs_mul]
    _ ≤ δ1 * Bb + Bs * δ2 := by
        gcongr <;> first | exact le_trans (abs_nonneg _) h1 | exact le_trans (abs_nonneg _) hs
lemma icpt_close (s0 s1 s2 t0 t1 a0 a1 a2 b0 b1 T0 δ : ℝ)
    (hs0 : |s0| ≤ 1) (hs1 : |s1| ≤ 1) (hs2 : |s2| ≤ 1) (ht0 : |t0| ≤ T0) (ht1 : |t1| ≤ T0)
    (hD : 0 < s0 * s2 - s1 ^ 2) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ha0 : |a0 - s0| ≤ δ) (ha1 : |a1 - s1| ≤ δ) (ha2 : |a2 - s2| ≤ δ)
    (hb0 : |b0 - t0| ≤ δ) (hb1 : |b1 - t1| ≤ δ)
    (hsmall : (2 * T0 + 6) * δ ≤ (s0 * s2 - s1 ^ 2) / 2) :
    0 < a0 * a2 - a1 ^ 2 ∧
    |icpt a0 a1 a2 b0 b1 - icpt s0 s1 s2 t0 t1| ≤
      2 * ((s0 * s2 - s1 ^ 2) + 2 * T0) * (2 * T0 + 6) * δ / (s0 * s2 - s1 ^ 2) ^ 2 := by
  have hT0 : 0 ≤ T0 := le_trans (abs_nonneg _) ht0
  have absb (x y : ℝ) (B : ℝ) (hxy : |x - y| ≤ δ) (hy : |y| ≤ B) : |x| ≤ B + δ := by
    have := abs_sub_abs_le_abs_sub x y; linarith
  have hDd : |(a0 * a2 - a1 ^ 2) - (s0 * s2 - s1 ^ 2)| ≤ (2 * T0 + 6) * δ := by
    have e1 := prod_close a0 a2 s0 s2 δ δ 2 1 ha0 ha2 (by linarith [absb a2 s2 1 ha2 hs2]) hs0
    have e2 := prod_close a1 a1 s1 s1 δ δ 2 1 ha1 ha1 (by linarith [absb a1 s1 1 ha1 hs1]) hs1
    have : (a0 * a2 - a1 ^ 2) - (s0 * s2 - s1 ^ 2) = (a0 * a2 - s0 * s2) - (a1 * a1 - s1 * s1) := by
      ring
    rw [this]
    calc _ ≤ |a0 * a2 - s0 * s2| + |a1 * a1 - s1 * s1| := abs_sub _ _
      _ ≤ (δ * 2 + 1 * δ) + (δ * 2 + 1 * δ) := add_le_add e1 e2
      _ ≤ (2 * T0 + 6) * δ := by nlinarith
  have hNd : |(a2 * b0 - a1 * b1) - (s2 * t0 - s1 * t1)| ≤ (2 * T0 + 6) * δ := by
    have e1 := prod_close a2 b0 s2 t0 δ δ (T0 + 1) 1 ha2 hb0 (by linarith [absb b0 t0 T0 hb0 ht0])
      hs2
    have e2 := prod_close a1 b1 s1 t1 δ δ (T0 + 1) 1 ha1 hb1 (by linarith [absb b1 t1 T0 hb1 ht1])
      hs1
    have : (a2 * b0 - a1 * b1) - (s2 * t0 - s1 * t1) = (a2 * b0 - s2 * t0) - (a1 * b1 - s1 * t1) := by
      ring
    rw [this]
    calc _ ≤ |a2 * b0 - s2 * t0| + |a1 * b1 - s1 * t1| := abs_sub _ _
      _ ≤ (δ * (T0 + 1) + 1 * δ) + (δ * (T0 + 1) + 1 * δ) := add_le_add e1 e2
      _ ≤ (2 * T0 + 6) * δ := by nlinarith
  have hN : |s2 * t0 - s1 * t1| ≤ 2 * T0 := by
    calc |s2 * t0 - s1 * t1| ≤ |s2 * t0| + |s1 * t1| := abs_sub _ _
      _ = |s2| * |t0| + |s1| * |t1| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * T0 + 1 * T0 := by gcongr
      _ = 2 * T0 := by ring
  constructor
  · have := (abs_le.1 hDd).1; linarith
  · unfold icpt
    refine (ratio_close _ _ _ _ _ _ hD hNd hDd hsmall).trans ?_
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have : 0 ≤ (2 * T0 + 6) * δ := by positivity
    nlinarith [hN]
lemma meas_Z1 : Measurable fun ω : ℕ → Obs => Zt ω 1 := by
  unfold Zt; fun_prop
lemma meas_Y1 : Measurable fun ω : ℕ → Obs => Yt ω 1 := by
  unfold Yt; fun_prop
lemma cont_K0 : Continuous K0 := by unfold K0; fun_prop
lemma meas_kw (h : ℝ) : Measurable fun z : EReal => kw K0 h 0 z := by
  unfold kw
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact cont_K0.measurable.comp ((measurable_ereal_toReal.sub_const _).abs.div_const _)
lemma meas_indGe : Measurable fun z : EReal => indGe 0 z := by
  unfold indGe
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const
lemma meas_sideF (side : Bool) : Measurable (sideF side) := by
  unfold sideF
  cases side
  · exact (measurable_const.sub (meas_indGe.comp meas_Z1))
  · exact meas_indGe.comp meas_Z1
lemma meas_zc : Measurable fun ω : ℕ → Obs => zc 0 ω 1 := by
  unfold zc; exact (measurable_ereal_toReal.comp meas_Z1).sub_const _
lemma meas_gS (side : Bool) (j : ℕ) (h : ℝ) : Measurable (gS side j h) := by
  unfold gS
  exact ((((meas_kw h).comp meas_Z1).mul (meas_sideF side)).mul (meas_zc.pow_const _)).div_const _
lemma meas_gG (side : Bool) (j : ℕ) (h : ℝ) : Measurable (gG side j h .Y) := by
  unfold gG
  exact (((((meas_kw h).comp meas_Z1).mul (meas_sideF side)).mul (meas_zc.pow_const _)).mul
    (by simpa [Resp.at] using meas_Y1)).div_const _
lemma kw_nonneg (h : ℝ) (_hh : 0 < h) (z : EReal) : 0 ≤ kw K0 h 0 z := by
  unfold kw K0; split_ifs <;> simp
lemma kw_le_one (h : ℝ) (_hh : 0 < h) (z : EReal) : kw K0 h 0 z ≤ 1 := by
  unfold kw K0; split_ifs
  · norm_num
  · refine max_le (by norm_num) ?_
    have := abs_nonneg (abs (z.toReal - 0) / h)
    linarith
lemma kw_zc (h : ℝ) (hh : 0 < h) (z : EReal) (j : ℕ) :
    kw K0 h 0 z * |z.toReal - 0| ^ j ≤ kw K0 h 0 z * h ^ j := by
  by_cases hk : kw K0 h 0 z = 0
  · simp [hk]
  · have hlt : |z.toReal - 0| ≤ h := by
      unfold kw K0 at hk
      split_ifs at hk with hz
      · exact absurd rfl hk
      · by_contra hc
        have hc' := not_le.mp hc
        have : 1 ≤ abs (|z.toReal - 0| / h) := by
          rw [abs_of_nonneg (by positivity), le_div_iff₀ hh]; linarith
        apply hk; exact max_eq_left (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlt _)
      (kw_nonneg h hh z)
lemma sideF_cases (side : Bool) (ω : ℕ → Obs) : sideF side ω = 0 ∨ sideF side ω = 1 := by
  unfold sideF indGe; cases side <;> split_ifs <;> simp
lemma abs_sideF_le (side : Bool) (ω : ℕ → Obs) : |sideF side ω| ≤ 1 := by
  rcases sideF_cases side ω with h | h <;> rw [h] <;> norm_num
lemma abs_gS_le (side : Bool) (j : ℕ) (h : ℝ) (hh : 0 < h) (ω : ℕ → Obs) :
    |gS side j h ω| ≤ kw K0 h 0 (Zt ω 1) / h := by
  unfold gS
  rw [abs_div, abs_of_pos (pow_pos hh _), abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (kw_nonneg h hh _), div_le_div_iff₀ (pow_pos hh _) hh]
  have h1 := kw_zc h hh (Zt ω 1) j
  have h2 := abs_sideF_le side ω
  have hk := kw_nonneg h hh (Zt ω 1)
  unfold zc
  calc kw K0 h 0 (Zt ω 1) * |sideF side ω| * |(Zt ω 1).toReal - 0| ^ j * h
      ≤ kw K0 h 0 (Zt ω 1) * 1 * |(Zt ω 1).toReal - 0| ^ j * h := by gcongr
    _ ≤ kw K0 h 0 (Zt ω 1) * h ^ j * h := by rw [mul_one]; gcongr
    _ = kw K0 h 0 (Zt ω 1) * h ^ (j + 1) := by ring
lemma abs_gG_le (side : Bool) (j : ℕ) (h : ℝ) (hh : 0 < h) (ω : ℕ → Obs) :
    |gG side j h .Y ω| ≤ kw K0 h 0 (Zt ω 1) * |Yt ω 1| / h := by
  have : gG side j h .Y ω = gS side j h ω * Yt ω 1 := by
    unfold gG gS; simp only [Resp.at]; ring
  rw [this, abs_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (abs_gS_le side j h hh ω) (abs_nonneg _)
lemma gS_sq_le (side : Bool) (j : ℕ) (h : ℝ) (hh : 0 < h) (ω : ℕ → Obs) :
    gS side j h ω ^ 2 ≤ kw K0 h 0 (Zt ω 1) / h ^ 2 := by
  have h1 := abs_gS_le side j h hh ω
  have hk := kw_nonneg h hh (Zt ω 1)
  have hk1 := kw_le_one h hh (Zt ω 1)
  rw [← sq_abs]
  calc |gS side j h ω| ^ 2 ≤ (kw K0 h 0 (Zt ω 1) / h) ^ 2 := by gcongr
    _ = kw K0 h 0 (Zt ω 1) ^ 2 / h ^ 2 := by ring
    _ ≤ kw K0 h 0 (Zt ω 1) / h ^ 2 := by gcongr; nlinarith
lemma gG_sq_le (side : Bool) (j : ℕ) (h : ℝ) (hh : 0 < h) (ω : ℕ → Obs) :
    gG side j h .Y ω ^ 2 ≤ kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2 / h ^ 2 := by
  have h1 := abs_gG_le side j h hh ω
  have hk := kw_nonneg h hh (Zt ω 1)
  have hk1 := kw_le_one h hh (Zt ω 1)
  rw [← sq_abs]
  calc |gG side j h .Y ω| ^ 2 ≤ (kw K0 h 0 (Zt ω 1) * |Yt ω 1| / h) ^ 2 := by gcongr
    _ = kw K0 h 0 (Zt ω 1) ^ 2 * Yt ω 1 ^ 2 / h ^ 2 := by rw [div_pow, mul_pow, sq_abs]
    _ ≤ kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2 / h ^ 2 := by
        gcongr; nlinarith
lemma integrable_kw (h : ℝ) (hh : 0 < h) :
    Integrable (fun ω => kw K0 h 0 (Zt ω 1)) (law M0 0) :=
  (integrable_const (1 : ℝ)).mono' ((meas_kw h).comp meas_Z1).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (kw_nonneg h hh _)]; exact kw_le_one h hh _)
lemma int_kw (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    ∫ ω, kw K0 h 0 (Zt ω 1) ∂(law M0 0) = h / 12 := by
  have e1 := mom_run_right h hh hh' 0
  have e2 := mom_run_left h hh hh' 0
  simp only [pow_zero, mul_one] at e1 e2
  have hb : ∀ ω : ℕ → Obs, |kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1)| ≤ 1 := fun ω => by
    rw [abs_mul]
    have := abs_sideF_le true ω
    simp only [sideF, if_true] at this
    have h1 := kw_le_one h hh (Zt ω 1)
    rw [abs_of_nonneg (kw_nonneg h hh _)]
    nlinarith [abs_nonneg (indGe 0 (Zt ω 1)), kw_nonneg h hh (Zt ω 1)]
  have hi1 : Integrable (fun ω => kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1)) (law M0 0) :=
    (integrable_const (1 : ℝ)).mono'
      (((meas_kw h).comp meas_Z1).mul (meas_indGe.comp meas_Z1)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have hi2 : Integrable (fun ω => kw K0 h 0 (Zt ω 1) * (1 - indGe 0 (Zt ω 1))) (law M0 0) := by
    have := (integrable_kw h hh).sub hi1
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have : (fun ω => kw K0 h 0 (Zt ω 1)) = fun ω => kw K0 h 0 (Zt ω 1) * indGe 0 (Zt ω 1) +
      kw K0 h 0 (Zt ω 1) * (1 - indGe 0 (Zt ω 1)) := by funext ω; ring
  rw [this, integral_add hi1 hi2, e1, e2]
  push_cast; ring
lemma memLp_gS (side : Bool) (j : ℕ) (h : ℝ) (hh : 0 < h) : MemLp (gS side j h) 2 (law M0 0) :=
  MemLp.of_bound (meas_gS side j h).aestronglyMeasurable (1 / h) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact (abs_gS_le side j h hh ω).trans (by gcongr; exact kw_le_one h hh _))
lemma memLp_Y1 : MemLp (fun ω : ℕ → Obs => Yt ω 1) 2 (law M0 0) :=
  (memLp_two_iff_integrable_sq meas_Y1.aestronglyMeasurable).2 mom_Y1_sq
lemma memLp_gG (side : Bool) (j : ℕ) (h : ℝ) (hh : 0 < h) :
    MemLp (gG side j h .Y) 2 (law M0 0) := by
  refine MemLp.of_le (memLp_Y1.const_mul (1 / h)) (meas_gG side j h).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / h)]
  refine (abs_gG_le side j h hh ω).trans ?_
  rw [div_eq_mul_inv, one_div, mul_comm (h⁻¹)]
  gcongr
  calc kw K0 h 0 (Zt ω 1) * |Yt ω 1| ≤ 1 * |Yt ω 1| := by
        gcongr; exact kw_le_one h hh _
    _ = |Yt ω 1| := one_mul _
lemma int_gS_sq_le (side : Bool) (j : ℕ) (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    ∫ ω, gS side j h ω ^ 2 ∂(law M0 0) ≤ 1 / (12 * h) := by
  have hi : Integrable (fun ω => gS side j h ω ^ 2) (law M0 0) :=
    (memLp_two_iff_integrable_sq (meas_gS side j h).aestronglyMeasurable).1 (memLp_gS side j h hh)
  calc ∫ ω, gS side j h ω ^ 2 ∂(law M0 0) ≤ ∫ ω, kw K0 h 0 (Zt ω 1) / h ^ 2 ∂(law M0 0) :=
        integral_mono hi ((integrable_kw h hh).div_const _) (fun ω => gS_sq_le side j h hh ω)
    _ = 1 / (12 * h) := by
        rw [integral_div, int_kw h hh hh']; field_simp
lemma f1_le (y z : ℝ) : f1 y z ≤ 1 / 6 := by
  have hphi : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1 := fun x => by
    unfold phi
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hse : |sgn y * epsY y| ≤ 1 / 12 := by
    unfold sgn epsY
    have key : 1 ≤ |y| → |y| ^ (-(1 : ℝ) / 8) / 12 ≤ 1 / 12 ∧ 0 ≤ |y| ^ (-(1 : ℝ) / 8) / 12 :=
      fun hy => ⟨by gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num),
        by positivity⟩
    split_ifs with h1 h2
    · have := key (by rw [abs_of_nonneg (by linarith)]; exact h1)
      rw [one_mul, abs_of_nonneg this.2]; exact this.1
    · have := key (by rw [abs_of_nonpos (by linarith)]; linarith)
      rw [neg_one_mul, abs_neg, abs_of_nonneg this.2]; exact this.1
    · simp
  unfold f1
  have hd : |phi (|y| * z) - phi (|y| * (z - 1 / 2))| ≤ 1 := by
    have a := hphi (|y| * z); have b := hphi (|y| * (z - 1 / 2))
    rw [abs_le]; constructor <;> linarith
  have : sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2))) ≤ 1 / 12 := by
    calc _ ≤ |sgn y * epsY y * (phi (|y| * z) - phi (|y| * (z - 1 / 2)))| := le_abs_self _
      _ = |sgn y * epsY y| * |phi (|y| * z) - phi (|y| * (z - 1 / 2))| := abs_mul _ _
      _ ≤ 1 / 12 * 1 := by gcongr
      _ = 1 / 12 := by norm_num
  split_ifs <;> linarith
lemma kw_coe_le (h : ℝ) (hh : 0 < h) (z : ℝ) :
    kw K0 h 0 (z : EReal) ≤ Set.indicator (Set.Icc (-h) h) (fun _ => (1 : ℝ)) z := by
  by_cases hz : z ∈ Set.Icc (-h) h
  · rw [Set.indicator_of_mem hz]; exact kw_le_one h hh _
  · rw [Set.indicator_of_notMem hz]
    have : h < |z| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact hz
    unfold kw K0
    rw [if_neg (EReal.coe_ne_bot z), EReal.toReal_coe, sub_zero]
    refine max_le le_rfl ?_
    have : 1 ≤ abs (|z| / h) := by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ hh]; linarith
    linarith
lemma kwY_lint (h : ℝ) (hh : 0 < h) :
    ∫⁻ ω, ENNReal.ofReal (kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2) ∂(law M0 0) ≤
      ENNReal.ofReal (2 * h / 3) * ∫⁻ ω, ENNReal.ofReal (Yt ω 1 ^ 2) ∂(law M0 0) := by
  have e1 := lintegral_ZY1 (fun z y => ENNReal.ofReal (kw K0 h 0 z * y ^ 2))
    (ENNReal.measurable_ofReal.comp (((meas_kw h).comp measurable_fst).mul
      (measurable_snd.pow_const 2)))
  have e2 := lintegral_ZY1 (fun _ y => ENNReal.ofReal (y ^ 2))
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2))
  rw [e1, e2]
  simp only [kw_bot, zero_mul, ENNReal.ofReal_zero, mul_zero, zero_add]
  have hq : Measurable fun y => ENNReal.ofReal (qY y ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_qY.pow_const 2)
  have inner : ∀ y, ∫⁻ z : ℝ, ENNReal.ofReal (f1 y z) * ENNReal.ofReal (kw K0 h 0 (z : EReal) *
      qY y ^ 2) ≤ ENNReal.ofReal (h / 3) * ENNReal.ofReal (qY y ^ 2) := by
    intro y
    calc ∫⁻ z : ℝ, ENNReal.ofReal (f1 y z) * ENNReal.ofReal (kw K0 h 0 (z : EReal) * qY y ^ 2)
        ≤ ∫⁻ z : ℝ, Set.indicator (Set.Icc (-h) h)
            (fun _ => ENNReal.ofReal (1 / 6) * ENNReal.ofReal (qY y ^ 2)) z := by
          refine lintegral_mono fun z => ?_
          have hk := kw_coe_le h hh z
          by_cases hz : z ∈ Set.Icc (-h) h
          · rw [Set.indicator_of_mem hz] at hk ⊢
            gcongr
            · exact f1_le y z
            · calc kw K0 h 0 (z : EReal) * qY y ^ 2 ≤ 1 * qY y ^ 2 := by gcongr
                _ = qY y ^ 2 := one_mul _
          · rw [Set.indicator_of_notMem hz] at hk ⊢
            have h0 : kw K0 h 0 (z : EReal) = 0 := le_antisymm hk (kw_nonneg h hh _)
            simp [h0]
      _ = ENNReal.ofReal (1 / 6) * ENNReal.ofReal (qY y ^ 2) * ENNReal.ofReal (h - -h) := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal (h / 3) * ENNReal.ofReal (qY y ^ 2) := by
          rw [mul_comm (ENNReal.ofReal (1 / 6)), mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            mul_comm]
          congr 2; ring
  calc ∫⁻ y, ∫⁻ z : ℝ, ENNReal.ofReal (f1 y z) * ENNReal.ofReal (kw K0 h 0 (z : EReal) *
        qY y ^ 2) ∂volume ∂nuY0
      ≤ ∫⁻ y, ENNReal.ofReal (h / 3) * ENNReal.ofReal (qY y ^ 2) ∂nuY0 := lintegral_mono inner
    _ = ENNReal.ofReal (2 * h / 3) * ∫⁻ y, (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (qY y ^ 2) ∂nuY0 := by
        rw [lintegral_const_mul _ hq, lintegral_const_mul _ hq, ← mul_assoc]
        congr 1
        rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        gcongr with y
        exact le_self_add
lemma kwY_bound (h : ℝ) (hh : 0 < h) :
    ∫ ω, kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2 ∂(law M0 0) ≤
      2 * h / 3 * ∫ ω, Yt ω 1 ^ 2 ∂(law M0 0) := by
  have hnn : ∀ ω : ℕ → Obs, 0 ≤ kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2 := fun ω =>
    mul_nonneg (kw_nonneg h hh _) (sq_nonneg _)
  have hi : Integrable (fun ω => kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2) (law M0 0) :=
    mom_Y1_sq.mono' (((meas_kw h).comp meas_Z1).mul (meas_Y1.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
        calc kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2 ≤ 1 * Yt ω 1 ^ 2 := by
              gcongr; exact kw_le_one h hh _
          _ = Yt ω 1 ^ 2 := one_mul _)
  have a1 := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn)
  have a2 := ofReal_integral_eq_lintegral_ofReal mom_Y1_sq (ae_of_all _ fun ω => sq_nonneg _)
  have := kwY_lint h hh
  rw [← a1, ← a2, ← ENNReal.ofReal_mul (by positivity)] at this
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun ω => sq_nonneg _))).1 this
def EY2 : ℝ := ∫ ω, Yt ω 1 ^ 2 ∂(law M0 0)
lemma int_gG_sq_le (side : Bool) (j : ℕ) (h : ℝ) (hh : 0 < h) :
    ∫ ω, gG side j h .Y ω ^ 2 ∂(law M0 0) ≤ 2 / (3 * h) * EY2 := by
  have hi : Integrable (fun ω => gG side j h .Y ω ^ 2) (law M0 0) :=
    (memLp_two_iff_integrable_sq (meas_gG side j h).aestronglyMeasurable).1
      (memLp_gG side j h hh)
  have hi2 : Integrable (fun ω => kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2) (law M0 0) :=
    mom_Y1_sq.mono' (((meas_kw h).comp meas_Z1).mul (meas_Y1.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kw_nonneg h hh _) (sq_nonneg _))]
        calc kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2 ≤ 1 * Yt ω 1 ^ 2 := by
              gcongr; exact kw_le_one h hh _
          _ = Yt ω 1 ^ 2 := one_mul _)
  calc ∫ ω, gG side j h .Y ω ^ 2 ∂(law M0 0)
      ≤ ∫ ω, kw K0 h 0 (Zt ω 1) * Yt ω 1 ^ 2 / h ^ 2 ∂(law M0 0) :=
        integral_mono hi (hi2.div_const _) (fun ω => gG_sq_le side j h hh ω)
    _ ≤ 2 * h / 3 * EY2 / h ^ 2 := by
        rw [integral_div]; gcongr; exact kwY_bound h hh
    _ = 2 / (3 * h) * EY2 := by field_simp
lemma EY2_nonneg : 0 ≤ EY2 := integral_nonneg fun _ => sq_nonneg _
lemma int_gS_true (j : ℕ) (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    ∫ ω, gS true j h ω ∂(law M0 0) = 1 / (12 * ((j + 1) * (j + 2))) := by
  simp only [gS, sideF, if_true]
  rw [integral_div, mom_run_right h hh hh' j]
  have : h ^ (j + 1) ≠ 0 := pow_ne_zero _ hh.ne'
  field_simp
lemma int_gS_false (j : ℕ) (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    ∫ ω, gS false j h ω ∂(law M0 0) = (-1) ^ j / (12 * ((j + 1) * (j + 2))) := by
  simp only [gS, sideF, Bool.false_eq_true, if_false]
  rw [integral_div, mom_run_left h hh hh' j]
  have : h ^ (j + 1) ≠ 0 := pow_ne_zero _ hh.ne'
  field_simp
lemma int_gG_true (j : ℕ) (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    ∫ ω, gG true j h .Y ω ∂(law M0 0) = qbar / (12 * ((j + 1) * (j + 2))) +
        5 / 48 * Iphi * h ^ ((3 : ℝ) / 2) * (1 / ((j : ℝ) + 5 / 2) - 1 / ((j : ℝ) + 7 / 2)) := by
  simp only [gG, sideF, if_true, Resp.at]
  rw [integral_div, mom_resp_right h hh hh' j]
  have : h ^ (j + 1) ≠ 0 := pow_ne_zero _ hh.ne'
  field_simp
lemma int_gG_false (j : ℕ) (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    ∫ ω, gG false j h .Y ω ∂(law M0 0) = (-1) ^ j * qbar / (12 * ((j + 1) * (j + 2))) := by
  simp only [gG, sideF, Bool.false_eq_true, if_false, Resp.at]
  rw [integral_div, mom_resp_left h hh hh' j]
  have : h ^ (j + 1) ≠ 0 := pow_ne_zero _ hh.ne'
  field_simp
lemma cheb_avg {n : ℕ} (hn : 0 < n) (g : (ℕ → Obs) → ℝ) (hg : MemLp g 2 (law M0 0)) {δ : ℝ}
    (hδ : 0 < δ) :
    sampleLaw M0 0 n {D | δ ≤ |avg g D - ∫ ω, g ω ∂(law M0 0)|} ≤
      ENNReal.ofReal ((∫ ω, g ω ^ 2 ∂(law M0 0)) / (n * δ ^ 2)) := by
  set μ := sampleLaw M0 0 n with hμ
  have hX : ∀ i : Fin n, MemLp (fun D : Sample n => g (D i)) 2 μ := fun i =>
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => law M0 0) i)
  have hS : avg g = fun D : Sample n => (1 / (n : ℝ)) * (∑ i, fun D : Sample n => g (D i)) D := by
    funext D; simp [avg, Finset.sum_apply]
  have hmem : MemLp (avg g) 2 μ := by
    rw [hS]
    exact (memLp_finsetSum' _ (fun i _ => hX i)).const_mul _
  have hmean : μ[avg g] = ∫ ω, g ω ∂(law M0 0) := by
    simp only [avg]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hX i).integrable one_le_two)]
    have : ∀ i : Fin n, ∫ D, g (D i) ∂μ = ∫ ω, g ω ∂(law M0 0) := by
      intro i
      have hm : MeasurePreserving (fun D : Sample n => D i) μ (law M0 0) :=
        measurePreserving_eval (fun _ : Fin n => law M0 0) i
      have := integral_map (μ := μ) (φ := fun D : Sample n => D i)
        (measurable_pi_apply i).aemeasurable (f := g) (by rw [hm.map_eq]; exact hg.1)
      rw [hm.map_eq] at this; exact this.symm
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hvar : variance (avg g) μ ≤ (∫ ω, g ω ^ 2 ∂(law M0 0)) / n := by
    rw [hS, variance_const_mul, hμ, sampleLaw, variance_sum_pi (fun _ => hg)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := variance_le_expectation_sq (μ := law M0 0) hg.1
    rw [div_pow, one_pow, show (∫ ω, g ω ^ 2 ∂(law M0 0)) = (law M0 0)[g ^ 2] from rfl]
    rw [show 1 / (n:ℝ) ^ 2 * (n * variance g (law M0 0)) = variance g (law M0 0) / n by
      field_simp]
    gcongr
  have h1 := meas_ge_le_variance_div_sq hmem hδ
  rw [hmean] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  calc variance (avg g) μ / δ ^ 2 ≤ ((∫ ω, g ω ^ 2 ∂(law M0 0)) / n) / δ ^ 2 := by gcongr
    _ = _ := by rw [div_div]
lemma ae_good : ∀ᵐ ω ∂(law M0 0), Good ω := by
  filter_upwards [ae_Z0_bot, ae_At_eq] with ω h1 h2
  exact ⟨h1, h2 1⟩
lemma ae_good_sample (n : ℕ) : ∀ᵐ D ∂(sampleLaw M0 0 n), ∀ i, Good (D i) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => law M0 0) i).quasiMeasurePreserving.ae ae_good
def gk (side : Bool) (k : Fin 5) (h : ℝ) : (ℕ → Obs) → ℝ :=
  if (k : ℕ) < 3 then gS side k h else gG side ((k : ℕ) - 3) h .Y
def Cst : ℝ := 1 / 12 + 2 / 3 * EY2
lemma memLp_gk (side : Bool) (k : Fin 5) (h : ℝ) (hh : 0 < h) :
    MemLp (gk side k h) 2 (law M0 0) := by
  unfold gk; split_ifs
  · exact memLp_gS side k h hh
  · exact memLp_gG side _ h hh
lemma int_gk_sq_le (side : Bool) (k : Fin 5) (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    ∫ ω, gk side k h ω ^ 2 ∂(law M0 0) ≤ Cst / h := by
  have hE := EY2_nonneg
  unfold gk Cst; split_ifs
  · refine (int_gS_sq_le side k h hh hh').trans ?_
    rw [div_le_div_iff₀ (by positivity) hh]; nlinarith
  · refine (int_gG_sq_le side _ h hh).trans ?_
    rw [add_div]
    have : 2 / (3 * h) * EY2 = 2 / 3 * EY2 / h := by field_simp
    rw [this]
    have : 0 ≤ 1 / 12 / h := by positivity
    linarith
lemma h0_pos (n : ℕ) : 0 < h0 n := by unfold h0; positivity
lemma h0_small : ∀ᶠ n : ℕ in atTop, h0 n ≤ 1 / 4 := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := h1.comp h2
  have := (tendsto_order.1 h3).2 (1 / 4) (by norm_num)
  filter_upwards [this] with n hn
  unfold h0
  rw [show (-(1 : ℝ) / 5) = -(1 / 5 : ℝ) by ring]
  exact hn.le
lemma nh4_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * h0 n ^ 4) atTop atTop := by
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 5 : ℝ) / 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp h2).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h3
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : h0 n ^ 4 = ((n : ℝ) + 1) ^ (-(4 : ℝ) / 5) := by
    unfold h0
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
  have e2 : ((n : ℝ) + 1) ^ (1 / 5 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(4 : ℝ) / 5) := by
    conv_rhs => arg 1; rw [← Real.rpow_one ((n : ℝ) + 1)]
    rw [← Real.rpow_add hp]; norm_num
  show _ ≤ (n : ℝ) * h0 n ^ 4
  rw [e, e2]
  have : 0 < ((n : ℝ) + 1) ^ (-(4 : ℝ) / 5) := by positivity
  nlinarith
lemma pop_icpt_R (q I r : ℝ) :
    icpt (1 / 24) (1 / 72) (1 / 144) (q / 24 + I * r / 84) (q / 72 + 5 * I * r / 756) =
      q - 2 / 21 * I * r := by
  unfold icpt; ring
lemma pop_icpt_L (q : ℝ) : icpt (1 / 24) (-1 / 72) (1 / 144) (q / 24) (-q / 72) = q := by
  unfold icpt; ring
lemma mean_vals (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) :
    ∫ ω, gk true 0 h ω ∂(law M0 0) = 1 / 24 ∧ ∫ ω, gk true 1 h ω ∂(law M0 0) = 1 / 72 ∧
    ∫ ω, gk true 2 h ω ∂(law M0 0) = 1 / 144 ∧ ∫ ω, gk false 0 h ω ∂(law M0 0) = 1 / 24 ∧
    ∫ ω, gk false 1 h ω ∂(law M0 0) = -1 / 72 ∧ ∫ ω, gk false 2 h ω ∂(law M0 0) = 1 / 144 ∧
    ∫ ω, gk true 3 h ω ∂(law M0 0) = qbar / 24 + Iphi * h ^ ((3 : ℝ) / 2) / 84 ∧
    ∫ ω, gk true 4 h ω ∂(law M0 0) = qbar / 72 + 5 * Iphi * h ^ ((3 : ℝ) / 2) / 756 ∧
    ∫ ω, gk false 3 h ω ∂(law M0 0) = qbar / 24 ∧
    ∫ ω, gk false 4 h ω ∂(law M0 0) = -qbar / 72 := by
  simp only [gk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [if_pos (by norm_num), int_gS_true 0 h hh hh']; norm_num
  · rw [if_pos (by norm_num), int_gS_true 1 h hh hh']; norm_num
  · rw [if_pos (by norm_num), int_gS_true 2 h hh hh']; norm_num
  · rw [if_pos (by norm_num), int_gS_false 0 h hh hh']; norm_num
  · rw [if_pos (by norm_num), int_gS_false 1 h hh hh']; norm_num
  · rw [if_pos (by norm_num), int_gS_false 2 h hh hh']; norm_num
  · rw [if_neg (by decide)]
    erw [int_gG_true 0 h hh hh']; norm_num; ring
  · rw [if_neg (by decide)]
    erw [int_gG_true 1 h hh hh']; norm_num; ring
  · rw [if_neg (by decide)]
    erw [int_gG_false 0 h hh hh']; norm_num
  · rw [if_neg (by decide)]
    erw [int_gG_false 1 h hh hh']; norm_num
def Ddc : ℝ := 1 / 10368
def T0c : ℝ := |qbar| + Iphi + 1
def Lc : ℝ := 2 * (Ddc + 2 * T0c) * (2 * T0c + 6) / Ddc ^ 2
def kap : ℝ := min (Iphi / (42 * Lc)) (min (1 / 48) (Ddc / (2 * (2 * T0c + 6))))
lemma T0c_pos : 0 < T0c := by have := Iphi_pos; unfold T0c; positivity
lemma Ddc_pos : 0 < Ddc := by unfold Ddc; norm_num
lemma Lc_pos : 0 < Lc := by have := T0c_pos; have := Ddc_pos; unfold Lc; positivity
lemma kap_pos : 0 < kap := by
  have := T0c_pos; have := Ddc_pos; have := Lc_pos; have := Iphi_pos
  exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
lemma absT_R0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |qbar / 24 + Iphi * r / 84| ≤ T0c := by
  have hI := Iphi_pos
  have h1 : Iphi * r ≤ Iphi := by nlinarith
  have h2 : 0 ≤ Iphi * r := by positivity
  unfold T0c
  rw [abs_le]; constructor <;> linarith [neg_abs_le qbar, le_abs_self qbar]
lemma absT_R1 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |qbar / 72 + 5 * Iphi * r / 756| ≤ T0c := by
  have hI := Iphi_pos
  have h1 : Iphi * r ≤ Iphi := by nlinarith
  have h2 : 0 ≤ Iphi * r := by positivity
  unfold T0c
  rw [abs_le]; constructor <;> linarith [neg_abs_le qbar, le_abs_self qbar]
lemma absT_L0 : |qbar / 24| ≤ T0c := by
  have hI := Iphi_pos
  unfold T0c
  rw [abs_le]; constructor <;> linarith [neg_abs_le qbar, le_abs_self qbar]
lemma absT_L1 : |-qbar / 72| ≤ T0c := by
  have hI := Iphi_pos
  unfold T0c
  rw [abs_le]; constructor <;> linarith [neg_abs_le qbar, le_abs_self qbar]
lemma tau_bound (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) {n : ℕ} (D : Sample n)
    (hG' : ∀ i, Good (D i))
    (hc : ∀ side k, |avg (gk side k h) D - ∫ ω, gk side k h ω ∂(law M0 0)| ≤
      kap * h ^ ((3 : ℝ) / 2)) :
    tauHatRD 1 0 K0 h 1 D ≤ -(1 / 21) * Iphi * h ^ ((3 : ℝ) / 2) := by
  have hI := Iphi_pos
  have hT0 := T0c_pos
  have hL := Lc_pos
  have hDd := Ddc_pos
  have hκ := kap_pos
  have hκ1 : kap ≤ Iphi / (42 * Lc) := min_le_left _ _
  have hκ2 : kap ≤ 1 / 48 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : kap ≤ Ddc / (2 * (2 * T0c + 6)) := (min_le_right _ _).trans (min_le_right _ _)
  set r : ℝ := h ^ ((3 : ℝ) / 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one hh.le (by linarith) (by norm_num)
  set δ := kap * r with hδd
  have hδ : 0 < δ := mul_pos hκ hr0
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mean_vals h hh hh'
  have k0 : ∀ side, gk side 0 h = gS side 0 h := fun _ => by simp [gk]
  have k1 : ∀ side, gk side 1 h = gS side 1 h := fun _ => by simp [gk]
  have k2 : ∀ side, gk side 2 h = gS side 2 h := fun _ => by simp [gk]
  have k3 : ∀ side, gk side 3 h = gG side 0 h .Y := fun _ => by simp [gk]
  have k4 : ∀ side, gk side 4 h = gG side 1 h .Y := fun _ => by simp [gk]
  have c0 := hc true 0; rw [m0, k0] at c0
  have c1 := hc true 1; rw [m1, k1] at c1
  have c2 := hc true 2; rw [m2, k2] at c2
  have c3 := hc false 0; rw [m3, k0] at c3
  have c4 := hc false 1; rw [m4, k1] at c4
  have c5 := hc false 2; rw [m5, k2] at c5
  have c6 := hc true 3; rw [m6, k3] at c6
  have c7 := hc true 4; rw [m7, k4] at c7
  have c8 := hc false 3; rw [m8, k3] at c8
  have c9 := hc false 4; rw [m9, k4] at c9
  have hδ48 : δ ≤ 1 / 48 := by
    calc δ = kap * r := rfl
      _ ≤ 1 / 48 * 1 := mul_le_mul hκ2 hr1 hr0.le (by norm_num)
      _ = 1 / 48 := by norm_num
  have hδ1 : δ ≤ 1 := by linarith
  have hsm : (2 * T0c + 6) * δ ≤ Ddc / 2 := by
    have : δ ≤ Ddc / (2 * (2 * T0c + 6)) := by
      calc δ = kap * r := rfl
        _ ≤ Ddc / (2 * (2 * T0c + 6)) * 1 := mul_le_mul hκ3 hr1 hr0.le (by positivity)
        _ = _ := mul_one _
    rw [le_div_iff₀ (by positivity)] at this
    calc (2 * T0c + 6) * δ = δ * (2 * (2 * T0c + 6)) / 2 := by ring
      _ ≤ Ddc / 2 := by linarith
  have eR : (1 / 24 : ℝ) * (1 / 144) - (1 / 72) ^ 2 = Ddc := by unfold Ddc; norm_num
  have eL : (1 / 24 : ℝ) * (1 / 144) - (-1 / 72) ^ 2 = Ddc := by unfold Ddc; norm_num
  obtain ⟨hRpos, hRc⟩ := icpt_close (1 / 24) (1 / 72) (1 / 144) (qbar / 24 + Iphi * r / 84)
    (qbar / 72 + 5 * Iphi * r / 756) _ _ _ _ _ T0c δ (by norm_num) (by norm_num) (by norm_num)
    (absT_R0 r hr0.le hr1) (absT_R1 r hr0.le hr1) (by rw [eR]; exact hDd) hδ.le hδ1
    c0 c1 c2 c6 c7 (by rw [eR]; exact hsm)
  obtain ⟨hLpos, hLc⟩ := icpt_close (1 / 24) (-1 / 72) (1 / 144) (qbar / 24)
    (-qbar / 72) _ _ _ _ _ T0c δ (by norm_num) (by norm_num) (by norm_num)
    absT_L0 absT_L1 (by rw [eL]; exact hDd) hδ.le hδ1 c3 c4 c5 c8 c9 (by rw [eL]; exact hsm)
  rw [eR, pop_icpt_R] at hRc
  rw [eL, pop_icpt_L] at hLc
  have hNR : NonDeg true h D := ⟨by have := (abs_le.1 c0).1; linarith, hRpos⟩
  have hNL : NonDeg false h D := ⟨by have := (abs_le.1 c3).1; linarith, hLpos⟩
  have hLδ : 2 * (Ddc + 2 * T0c) * (2 * T0c + 6) * δ / Ddc ^ 2 ≤ Iphi / 42 * r := by
    have e : 2 * (Ddc + 2 * T0c) * (2 * T0c + 6) * δ / Ddc ^ 2 = Lc * kap * r := by
      rw [hδd]; unfold Lc; ring
    rw [e]
    have : Lc * kap ≤ Iphi / 42 := by
      calc Lc * kap ≤ Lc * (Iphi / (42 * Lc)) := by gcongr
        _ = Iphi / 42 := by field_simp
    exact mul_le_mul_of_nonneg_right this hr0.le
  have key : tauHat 1 0 K0 h 1 .Y D ≤ -(1 / 21) * Iphi * r := by
    rw [tauHat_eq h hh .Y D hG' hNR hNL]
    have a := (abs_le.1 hRc).2
    have b := (abs_le.1 hLc).1
    linarith
  unfold tauHatRD
  rw [tauHat_A h hh D hG' hNR hNL, div_one]
  exact key
lemma sqrt_r (n : ℕ) (h : ℝ) (hn : (0 : ℝ) ≤ n) (hh : 0 < h) :
    Real.sqrt ((n : ℝ) * h) * h ^ ((3 : ℝ) / 2) = Real.sqrt ((n : ℝ) * h ^ 4) := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hh, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hn, Real.sqrt_mul hn, show h ^ 4 = (h ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  calc √(n : ℝ) * √h * (h * √h) = √(n : ℝ) * h * (√h * √h) := by ring
    _ = √(n : ℝ) * h * h := by rw [Real.mul_self_sqrt hh.le]
    _ = √(n : ℝ) * h ^ 2 := by ring
lemma bad_prob {n : ℕ} (hn : 0 < n) (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) (p : Bool × Fin 5) :
    sampleLaw M0 0 n {D | kap * h ^ ((3 : ℝ) / 2) ≤
        |avg (gk p.1 p.2 h) D - ∫ ω, gk p.1 p.2 h ω ∂(law M0 0)|} ≤
      ENNReal.ofReal (Cst / (kap ^ 2 * ((n : ℝ) * h ^ 4))) := by
  have hκ := kap_pos
  have hr0 : 0 < h ^ ((3 : ℝ) / 2) := by positivity
  have hr2 : (h ^ ((3 : ℝ) / 2)) ^ 2 = h ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (cheb_avg hn _ (memLp_gk p.1 p.2 h hh) (mul_pos hκ hr0)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have := int_gk_sq_le p.1 p.2 h hh hh'
  calc (∫ ω, gk p.1 p.2 h ω ^ 2 ∂(law M0 0)) / (n * (kap * h ^ ((3 : ℝ) / 2)) ^ 2)
      ≤ (Cst / h) / (n * (kap * h ^ ((3 : ℝ) / 2)) ^ 2) := by gcongr
    _ = Cst / (kap ^ 2 * ((n : ℝ) * h ^ 4)) := by
        rw [mul_pow, hr2]; field_simp
theorem cx_emp_diverge (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ENNReal.ofReal (1 - ε) ≤ sampleLaw M0 0 n
      {D | Real.sqrt ((n : ℝ) * h0 n) * tauHatRD 1 0 K0 (h0 n) (Tn0 n) D ≤ -B} := by
  have hI := Iphi_pos
  have hκ := kap_pos
  have hC : 0 ≤ Cst := by unfold Cst; linarith [EY2_nonneg]
  have hev1 := nh4_tendsto.eventually_ge_atTop (10 * Cst / (kap ^ 2 * ε))
  have hev2 := nh4_tendsto.eventually_ge_atTop ((21 * |B| / Iphi) ^ 2)
  filter_upwards [h0_small, hev1, hev2, eventually_ge_atTop 1] with n hh' hn1 hn2 hn
  have hh := h0_pos n
  set h := h0 n with hdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set T := {D : Sample n | Real.sqrt ((n : ℝ) * h) * tauHatRD 1 0 K0 h (Tn0 n) D ≤ -B} with hTd
  set Bad : Bool × Fin 5 → Set (Sample n) := fun p =>
    {D | kap * h ^ ((3 : ℝ) / 2) ≤ |avg (gk p.1 p.2 h) D - ∫ ω, gk p.1 p.2 h ω ∂(law M0 0)|}
    with hBadd
  set NG : Set (Sample n) := {D | ¬ ∀ i, Good (D i)} with hNGd
  have hNG : sampleLaw M0 0 n NG = 0 := ae_iff.1 (ae_good_sample n)
  have hX : 0 < (n : ℝ) * h ^ 4 := by positivity
  have hU : sampleLaw M0 0 n ((⋃ p, Bad p) ∪ NG) ≤ ENNReal.ofReal ε := by
    calc sampleLaw M0 0 n ((⋃ p, Bad p) ∪ NG)
        ≤ sampleLaw M0 0 n (⋃ p, Bad p) + sampleLaw M0 0 n NG := measure_union_le _ _
      _ ≤ ∑ p, sampleLaw M0 0 n (Bad p) := by
          rw [hNG, add_zero]; exact measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p : Bool × Fin 5, ENNReal.ofReal (Cst / (kap ^ 2 * ((n : ℝ) * h ^ 4))) :=
          Finset.sum_le_sum fun p _ => bad_prob hn h hh hh' p
      _ = ENNReal.ofReal (10 * (Cst / (kap ^ 2 * ((n : ℝ) * h ^ 4)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at hn1
          nlinarith
  have hsub : ((⋃ p, Bad p) ∪ NG)ᶜ ⊆ T := by
    intro D hD
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hD
    obtain ⟨hB, hG⟩ := hD
    have hG' : ∀ i, Good (D i) := by simpa [hNGd] using hG
    have key := tau_bound h hh hh' D hG' (fun side k => (not_le.1 (hB (side, k))).le)
    have hbig : 21 * |B| / Iphi ≤ Real.sqrt ((n : ℝ) * h ^ 4) := by
      have := Real.sqrt_le_sqrt hn2
      rwa [Real.sqrt_sq (by positivity)] at this
    have hs := sqrt_r n h hn'.le hh
    have hsq0 : 0 ≤ Real.sqrt ((n : ℝ) * h) := Real.sqrt_nonneg _
    show Real.sqrt ((n : ℝ) * h) * tauHatRD 1 0 K0 h 1 D ≤ -B
    calc Real.sqrt ((n : ℝ) * h) * tauHatRD 1 0 K0 h 1 D
        ≤ Real.sqrt ((n : ℝ) * h) * (-(1 / 21) * Iphi * h ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left key hsq0
      _ = -(Iphi / 21) * (Real.sqrt ((n : ℝ) * h) * h ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ -(Iphi / 21) * (21 * |B| / Iphi) := by
          rw [hs]; exact mul_le_mul_of_nonpos_left hbig (by linarith)
      _ = -|B| := by field_simp
      _ ≤ -B := neg_le_neg (le_abs_self B)
  have h1 : (1 : ℝ≥0∞) ≤ sampleLaw M0 0 n T + sampleLaw M0 0 n Tᶜ := by
    rw [← measure_univ (μ := sampleLaw M0 0 n), ← Set.union_compl_self T]
    exact measure_union_le _ _
  have h2 := (measure_mono (Set.compl_subset_comm.1 hsub)).trans hU
  rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 (h1.trans (add_le_add le_rfl h2))
theorem cx_asymptotic_normality_false :
    ¬ (∀ (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
      (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ),
      Thm5Conditions M T γ c f K h Tn →
      ConvInDistNormal (sampleLaw M c)
        (fun n D => Real.sqrt ((n : ℝ) * h n) *
          (tauHatRD γ c K (h n) (Tn n) D - ratio9 M T γ c f - biasRD M T γ c f K (h n)))
        (VRD M T γ c f K)) := by
  intro H
  have hc := H M0 1 1 0 f0 K0 h0 Tn0 cx_cond
  unfold ConvInDistNormal at hc
  simp only [cx_ratio9, cx_biasRD, sub_zero] at hc
  set v := VRD M0 1 1 0 f0 K0
  have hcdf := tendsto_cdf_atBot (μ := normal0 v)
  have hev : ∀ᶠ x in atBot, cdf (normal0 v) x < 1 / 2 :=
    hcdf.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨x0, hx0⟩ := hev.exists
  set B : ℝ := -x0
  have hF : IsClosed (Set.Iic (-B)) := isClosed_Iic
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hc.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at hlim
  rw [show (fun x : ℝ => x) = id from rfl, Measure.map_id] at hlim
  have hνF : (normal0 v) (Set.Iic (-B)) < ENNReal.ofReal (1 / 2) := by
    have h1 : cdf (normal0 v) x0 = (normal0 v).real (Set.Iic x0) := cdf_eq_real _ _
    have : (normal0 v) (Set.Iic x0) = ENNReal.ofReal ((normal0 v).real (Set.Iic x0)) := by
      rw [ofReal_measureReal]
    simp only [B, neg_neg]
    rw [this, ← h1]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hx0
  have hlow : ENNReal.ofReal (3 / 4) ≤ limsup (fun n => (sampleLaw M0 0 n).map
      (fun D => Real.sqrt ((n : ℝ) * h0 n) * tauHatRD 1 0 K0 (h0 n) (Tn0 n) D) (Set.Iic (-B)))
      atTop := by
    apply le_limsup_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [cx_emp_diverge B (1 / 4) (by norm_num)] with n hn
    rw [Measure.map_apply_of_aemeasurable (hc.forall_aemeasurable n) measurableSet_Iic]
    have : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [this] at hn
    exact hn
  have := hlow.trans (hlim.trans hνF.le)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this
end D
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
theorem cx_emp_diverge : type_of% @D.cx_emp_diverge := @D.cx_emp_diverge
theorem cx_asymptotic_normality_false : type_of% @D.cx_asymptotic_normality_false := @D.cx_asymptotic_normality_false
end CX
end DynThreshRD
end
end
section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD
namespace CX
namespace E
open D
lemma tauY_bound (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 4) {n : ℕ} (D : Sample n)
    (hG' : ∀ i, Good (D i))
    (hc : ∀ side k, |avg (gk side k h) D - ∫ ω, gk side k h ω ∂(law M0 0)| ≤
      kap * h ^ ((3 : ℝ) / 2)) :
    tauHat 1 0 K0 h 1 .Y D ≤ -(1 / 21) * Iphi * h ^ ((3 : ℝ) / 2) := by
  have hI := Iphi_pos
  have hT0 := T0c_pos
  have hL := Lc_pos
  have hDd := Ddc_pos
  have hκ := kap_pos
  have hκ1 : kap ≤ Iphi / (42 * Lc) := min_le_left _ _
  have hκ2 : kap ≤ 1 / 48 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : kap ≤ Ddc / (2 * (2 * T0c + 6)) := (min_le_right _ _).trans (min_le_right _ _)
  set r : ℝ := h ^ ((3 : ℝ) / 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one hh.le (by linarith) (by norm_num)
  set δ := kap * r with hδd
  have hδ : 0 < δ := mul_pos hκ hr0
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mean_vals h hh hh'
  have k0 : ∀ side, gk side 0 h = gS side 0 h := fun _ => by simp [gk]
  have k1 : ∀ side, gk side 1 h = gS side 1 h := fun _ => by simp [gk]
  have k2 : ∀ side, gk side 2 h = gS side 2 h := fun _ => by simp [gk]
  have k3 : ∀ side, gk side 3 h = gG side 0 h .Y := fun _ => by simp [gk]
  have k4 : ∀ side, gk side 4 h = gG side 1 h .Y := fun _ => by simp [gk]
  have c0 := hc true 0; rw [m0, k0] at c0
  have c1 := hc true 1; rw [m1, k1] at c1
  have c2 := hc true 2; rw [m2, k2] at c2
  have c3 := hc false 0; rw [m3, k0] at c3
  have c4 := hc false 1; rw [m4, k1] at c4
  have c5 := hc false 2; rw [m5, k2] at c5
  have c6 := hc true 3; rw [m6, k3] at c6
  have c7 := hc true 4; rw [m7, k4] at c7
  have c8 := hc false 3; rw [m8, k3] at c8
  have c9 := hc false 4; rw [m9, k4] at c9
  have hδ48 : δ ≤ 1 / 48 := by
    calc δ = kap * r := rfl
      _ ≤ 1 / 48 * 1 := mul_le_mul hκ2 hr1 hr0.le (by norm_num)
      _ = 1 / 48 := by norm_num
  have hδ1 : δ ≤ 1 := by linarith
  have hsm : (2 * T0c + 6) * δ ≤ Ddc / 2 := by
    have : δ ≤ Ddc / (2 * (2 * T0c + 6)) := by
      calc δ = kap * r := rfl
        _ ≤ Ddc / (2 * (2 * T0c + 6)) * 1 := mul_le_mul hκ3 hr1 hr0.le (by positivity)
        _ = _ := mul_one _
    rw [le_div_iff₀ (by positivity)] at this
    calc (2 * T0c + 6) * δ = δ * (2 * (2 * T0c + 6)) / 2 := by ring
      _ ≤ Ddc / 2 := by linarith
  have eR : (1 / 24 : ℝ) * (1 / 144) - (1 / 72) ^ 2 = Ddc := by unfold Ddc; norm_num
  have eL : (1 / 24 : ℝ) * (1 / 144) - (-1 / 72) ^ 2 = Ddc := by unfold Ddc; norm_num
  obtain ⟨hRpos, hRc⟩ := icpt_close (1 / 24) (1 / 72) (1 / 144) (qbar / 24 + Iphi * r / 84)
    (qbar / 72 + 5 * Iphi * r / 756) _ _ _ _ _ T0c δ (by norm_num) (by norm_num) (by norm_num)
    (absT_R0 r hr0.le hr1) (absT_R1 r hr0.le hr1) (by rw [eR]; exact hDd) hδ.le hδ1
    c0 c1 c2 c6 c7 (by rw [eR]; exact hsm)
  obtain ⟨hLpos, hLc⟩ := icpt_close (1 / 24) (-1 / 72) (1 / 144) (qbar / 24)
    (-qbar / 72) _ _ _ _ _ T0c δ (by norm_num) (by norm_num) (by norm_num)
    absT_L0 absT_L1 (by rw [eL]; exact hDd) hδ.le hδ1 c3 c4 c5 c8 c9 (by rw [eL]; exact hsm)
  rw [eR, pop_icpt_R] at hRc
  rw [eL, pop_icpt_L] at hLc
  have hNR : NonDeg true h D := ⟨by have := (abs_le.1 c0).1; linarith, hRpos⟩
  have hNL : NonDeg false h D := ⟨by have := (abs_le.1 c3).1; linarith, hLpos⟩
  have hLδ : 2 * (Ddc + 2 * T0c) * (2 * T0c + 6) * δ / Ddc ^ 2 ≤ Iphi / 42 * r := by
    have e : 2 * (Ddc + 2 * T0c) * (2 * T0c + 6) * δ / Ddc ^ 2 = Lc * kap * r := by
      rw [hδd]; unfold Lc; ring
    rw [e]
    have : Lc * kap ≤ Iphi / 42 := by
      calc Lc * kap ≤ Lc * (Iphi / (42 * Lc)) := by gcongr
        _ = Iphi / 42 := by field_simp
    exact mul_le_mul_of_nonneg_right this hr0.le
  rw [tauHat_eq h hh .Y D hG' hNR hNL]
  have a := (abs_le.1 hRc).2
  have b := (abs_le.1 hLc).1
  linarith
theorem cxY_emp_diverge (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ENNReal.ofReal (1 - ε) ≤ sampleLaw M0 0 n
      {D | Real.sqrt ((n : ℝ) * h0 n) * tauHat 1 0 K0 (h0 n) (Tn0 n) .Y D ≤ -B} := by
  have hI := Iphi_pos
  have hκ := kap_pos
  have hC : 0 ≤ Cst := by unfold Cst; linarith [EY2_nonneg]
  have hev1 := nh4_tendsto.eventually_ge_atTop (10 * Cst / (kap ^ 2 * ε))
  have hev2 := nh4_tendsto.eventually_ge_atTop ((21 * |B| / Iphi) ^ 2)
  filter_upwards [h0_small, hev1, hev2, eventually_ge_atTop 1] with n hh' hn1 hn2 hn
  have hh := h0_pos n
  set h := h0 n with hdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set T := {D : Sample n | Real.sqrt ((n : ℝ) * h) * tauHat 1 0 K0 h (Tn0 n) .Y D ≤ -B} with hTd
  set Bad : Bool × Fin 5 → Set (Sample n) := fun p =>
    {D | kap * h ^ ((3 : ℝ) / 2) ≤ |avg (gk p.1 p.2 h) D - ∫ ω, gk p.1 p.2 h ω ∂(law M0 0)|}
    with hBadd
  set NG : Set (Sample n) := {D | ¬ ∀ i, Good (D i)} with hNGd
  have hNG : sampleLaw M0 0 n NG = 0 := ae_iff.1 (ae_good_sample n)
  have hX : 0 < (n : ℝ) * h ^ 4 := by positivity
  have hU : sampleLaw M0 0 n ((⋃ p, Bad p) ∪ NG) ≤ ENNReal.ofReal ε := by
    calc sampleLaw M0 0 n ((⋃ p, Bad p) ∪ NG)
        ≤ sampleLaw M0 0 n (⋃ p, Bad p) + sampleLaw M0 0 n NG := measure_union_le _ _
      _ ≤ ∑ p, sampleLaw M0 0 n (Bad p) := by
          rw [hNG, add_zero]; exact measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p : Bool × Fin 5, ENNReal.ofReal (Cst / (kap ^ 2 * ((n : ℝ) * h ^ 4))) :=
          Finset.sum_le_sum fun p _ => bad_prob hn h hh hh' p
      _ = ENNReal.ofReal (10 * (Cst / (kap ^ 2 * ((n : ℝ) * h ^ 4)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at hn1
          nlinarith
  have hsub : ((⋃ p, Bad p) ∪ NG)ᶜ ⊆ T := by
    intro D hD
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hD
    obtain ⟨hB, hG⟩ := hD
    have hG' : ∀ i, Good (D i) := by simpa [hNGd] using hG
    have key := tauY_bound h hh hh' D hG' (fun side k => (not_le.1 (hB (side, k))).le)
    have hbig : 21 * |B| / Iphi ≤ Real.sqrt ((n : ℝ) * h ^ 4) := by
      have := Real.sqrt_le_sqrt hn2
      rwa [Real.sqrt_sq (by positivity)] at this
    have hs := sqrt_r n h hn'.le hh
    have hsq0 : 0 ≤ Real.sqrt ((n : ℝ) * h) := Real.sqrt_nonneg _
    show Real.sqrt ((n : ℝ) * h) * tauHat 1 0 K0 h 1 .Y D ≤ -B
    calc Real.sqrt ((n : ℝ) * h) * tauHat 1 0 K0 h 1 .Y D
        ≤ Real.sqrt ((n : ℝ) * h) * (-(1 / 21) * Iphi * h ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left key hsq0
      _ = -(Iphi / 21) * (Real.sqrt ((n : ℝ) * h) * h ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ -(Iphi / 21) * (21 * |B| / Iphi) := by
          rw [hs]; exact mul_le_mul_of_nonpos_left hbig (by linarith)
      _ = -|B| := by field_simp
      _ ≤ -B := neg_le_neg (le_abs_self B)
  have h1 : (1 : ℝ≥0∞) ≤ sampleLaw M0 0 n T + sampleLaw M0 0 n Tᶜ := by
    rw [← measure_univ (μ := sampleLaw M0 0 n), ← Set.union_compl_self T]
    exact measure_union_le _ _
  have h2 := (measure_mono (Set.compl_subset_comm.1 hsub)).trans hU
  rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 (h1.trans (add_le_add le_rfl h2))
theorem cx_joint_asymptotic_normality_false :
    ¬ (∀ (M : Model) (T : ℕ∞) (γ c : ℝ)
      (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ),
      Thm5Conditions M T γ c f K h Tn →
      ConvInDistNormal2 (sampleLaw M c)
        (fun n D => Real.sqrt ((n : ℝ) * h n) * (tauHat γ c K (h n) (Tn n) .Y D -
          tauR M T γ c f .Y - 1 / 2 * h n ^ 2 * xi1 K * dmu2 M T γ c f .Y))
        (fun n D => Real.sqrt ((n : ℝ) * h n) * (tauHat γ c K (h n) (Tn n) .A D -
          tauR M T γ c f .A - 1 / 2 * h n ^ 2 * xi1 K * dmu2 M T γ c f .A))
        !![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
           VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A]) := by
  intro H
  have hc0 := H M0 1 1 0 f0 K0 h0 Tn0 cx_cond
  unfold ConvInDistNormal2 at hc0
  have hg : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0) := by fun_prop
  have hc := hc0.continuous_comp hg
  set ν : Measure ℝ := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    !![VGH M0 1 1 0 f0 K0 .Y .Y, VGH M0 1 1 0 f0 K0 .Y .A;
       VGH M0 1 1 0 f0 K0 .Y .A, VGH M0 1 1 0 f0 K0 .A .A]).map
    ((fun p : EuclideanSpace ℝ (Fin 2) => p 0) ∘ fun x => x) with hν
  have : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map hc.aemeasurable_limit
  have hcdf := tendsto_cdf_atBot (μ := ν)
  have hev : ∀ᶠ x in atBot, cdf ν x < 1 / 2 :=
    hcdf.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨x0, hx0⟩ := hev.exists
  set B : ℝ := -x0
  have hF : IsClosed (Set.Iic (-B)) := isClosed_Iic
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hc.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at hlim
  rw [← hν] at hlim
  have hνF : ν (Set.Iic (-B)) < ENNReal.ofReal (1 / 2) := by
    have h1 : cdf ν x0 = ν.real (Set.Iic x0) := cdf_eq_real _ _
    have : ν (Set.Iic x0) = ENNReal.ofReal (ν.real (Set.Iic x0)) := by
      rw [ofReal_measureReal]
    simp only [B, neg_neg]
    rw [this, ← h1]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hx0
  have hlow : ENNReal.ofReal (3 / 4) ≤ limsup (fun n => (sampleLaw M0 0 n).map
      ((fun p : EuclideanSpace ℝ (Fin 2) => p 0) ∘ fun D =>
        pair (Real.sqrt ((n : ℝ) * h0 n) * (tauHat 1 0 K0 (h0 n) (Tn0 n) .Y D -
          tauR M0 1 1 0 f0 .Y - 1 / 2 * h0 n ^ 2 * xi1 K0 * dmu2 M0 1 1 0 f0 .Y))
        (Real.sqrt ((n : ℝ) * h0 n) * (tauHat 1 0 K0 (h0 n) (Tn0 n) .A D -
          tauR M0 1 1 0 f0 .A - 1 / 2 * h0 n ^ 2 * xi1 K0 * dmu2 M0 1 1 0 f0 .A)))
      (Set.Iic (-B))) atTop := by
    apply le_limsup_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [cxY_emp_diverge B (1 / 4) (by norm_num)] with n hn
    rw [Measure.map_apply_of_aemeasurable (hc.forall_aemeasurable n) measurableSet_Iic]
    have : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [this] at hn
    refine hn.trans (le_of_eq ?_)
    congr 1
    ext D
    simp [pair, cx_tauR_Y, cx_dmu2_Y]
  have := hlow.trans (hlim.trans hνF.le)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this
end E
end CX
end DynThreshRD
end
end
open MeasureTheory ProbabilityTheory Filter in
theorem solution : ¬ (∀ (M : DynThreshRD.Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → DynThreshRD.PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ),
    DynThreshRD.Thm5Conditions M T γ c f K h Tn →
    DynThreshRD.ConvInDistNormal2 (DynThreshRD.sampleLaw M c)
      (fun n D => Real.sqrt ((n : ℝ) * h n) * (DynThreshRD.tauHat γ c K (h n) (Tn n) .Y D -
        DynThreshRD.tauR M T γ c f .Y - 1 / 2 * h n ^ 2 * DynThreshRD.xi1 K * DynThreshRD.dmu2 M T γ c f .Y))
      (fun n D => Real.sqrt ((n : ℝ) * h n) * (DynThreshRD.tauHat γ c K (h n) (Tn n) .A D -
        DynThreshRD.tauR M T γ c f .A - 1 / 2 * h n ^ 2 * DynThreshRD.xi1 K * DynThreshRD.dmu2 M T γ c f .A))
      !![DynThreshRD.VGH M T γ c f K .Y .Y, DynThreshRD.VGH M T γ c f K .Y .A;
         DynThreshRD.VGH M T γ c f K .Y .A, DynThreshRD.VGH M T γ c f K .A .A]) :=
  DynThreshRD.CX.E.cx_joint_asymptotic_normality_false
