-- Prove2me | solution 1 for VSPSqrt.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T23:06:59.960773+00:00
-- url     : https://prove2.me/submissions/1a5a67a9-648d-4794-95d9-972f48eacd04

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor
import Theorems.hex_08.hex_1a.Thm_VSPSqrt_lemma_6_5
import Theorems.hex_ca.hex_b8.Thm_VSPSqrt_lemma_2_1

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal


namespace VSPSqrt.Lemma36Aux.P1

open VSPSqrt

instance instP1ProbGaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instP1GaussGaussVec (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

/-- Pointwise bound `|x|^u ≤ (u/(2ce))^{u/2} exp(c x²)`. -/
lemma pow_le_exp_sq (c u x : ℝ) (hc : 0 < c) (hu : 0 < u) :
    |x| ^ u ≤ (u / (2 * c * Real.exp 1)) ^ (u / 2) * Real.exp (c * x ^ 2) := by
  set s := u / 2 with hs
  have hs0 : 0 < s := by positivity
  set y := c * x ^ 2 / s with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  have h2 : y ^ s ≤ Real.exp (s * y - s) := by
    calc y ^ s ≤ Real.exp (y - 1) ^ s := Real.rpow_le_rpow hy0 h1 hs0.le
      _ = Real.exp (s * y - s) := by rw [← Real.exp_mul]; ring_nf
  have hsy : s * y = c * x ^ 2 := by rw [hy]; field_simp
  have hxu : |x| ^ u = (x ^ 2) ^ s := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num [hs]; ring_nf
  have hyx : y ^ s = (c / s) ^ s * (x ^ 2) ^ s := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; rw [hy]; ring
  have hcs : 0 < (c / s) ^ s := by positivity
  rw [hxu]
  have key : (x ^ 2) ^ s ≤ ((c / s) ^ s)⁻¹ * Real.exp (- s) * Real.exp (c * x ^ 2) := by
    rw [hyx, hsy] at h2
    rw [Real.exp_sub] at h2
    rw [mul_assoc, ← Real.exp_add, le_inv_mul_iff₀ hcs]
    calc (c / s) ^ s * (x ^ 2) ^ s ≤ Real.exp (c * x ^ 2) / Real.exp s := h2
      _ = Real.exp (-s + c * x ^ 2) := by rw [Real.exp_add, Real.exp_neg]; ring
  refine key.trans (le_of_eq ?_)
  congr 1
  have : u / (2 * c * Real.exp 1) = (c / s)⁻¹ * (Real.exp 1)⁻¹ := by rw [hs]; field_simp
  rw [this, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
    Real.inv_rpow (by positivity), Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp,
    one_mul, Real.exp_neg]


lemma rpow_inv_le_max (M u : ℝ) (hM : 0 ≤ M) (hu : 1 ≤ u) : M ^ (1 / u) ≤ max 1 M := by
  have hu0 : 0 < u := by linarith
  rcases le_total M 1 with h | h
  · exact (Real.rpow_le_one hM h (by positivity)).trans (le_max_left _ _)
  · calc M ^ (1 / u) ≤ M ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h (by rw [div_le_one hu0]; exact hu)
      _ = M := Real.rpow_one M
      _ ≤ max 1 M := le_max_right _ _

lemma gauss1_moment : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 2 ≤ u →
    eLpNorm id (ENNReal.ofReal u) (gaussianReal 0 1) ≤ ENNReal.ofReal (C * Real.sqrt u) := by
  obtain ⟨c, hc, hint⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  set M := ∫ x, Real.exp (c * ‖x‖ ^ 2) ∂(gaussianReal 0 1) with hMdef
  have hM : 0 ≤ M := integral_nonneg fun x => (Real.exp_pos _).le
  have hce : 0 < 2 * c * Real.exp 1 := by positivity
  refine ⟨max 1 M / Real.sqrt (2 * c * Real.exp 1), by positivity, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  set K := (u / (2 * c * Real.exp 1)) ^ (u / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hu0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hu0.le]
  have hint2 : ∫⁻ x, ‖id x‖ₑ ^ u ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (K * M) := by
    rw [hMdef, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul K)
      (Filter.Eventually.of_forall fun x => by positivity)]
    refine lintegral_mono fun x => ?_
    rw [id, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hu0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := pow_le_exp_sq c u x hc hu0
    simpa [Real.norm_eq_abs, sq_abs] using this
  calc (∫⁻ x, ‖id x‖ₑ ^ u ∂(gaussianReal 0 1)) ^ (1 / u)
      ≤ (ENNReal.ofReal (K * M)) ^ (1 / u) := ENNReal.rpow_le_rpow hint2 (by positivity)
    _ = ENNReal.ofReal (K ^ (1 / u) * M ^ (1 / u)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow hK0 hM]
    _ ≤ ENNReal.ofReal (max 1 M / Real.sqrt (2 * c * Real.exp 1) * Real.sqrt u) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hK1 : K ^ (1 / u) = Real.sqrt u / Real.sqrt (2 * c * Real.exp 1) := by
          rw [hK, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.div_rpow hu0.le hce.le]
          congr 1; field_simp
        rw [hK1]
        have := rpow_inv_le_max M u hM (by linarith)
        have h2 : 0 ≤ Real.sqrt u / Real.sqrt (2 * c * Real.exp 1) := by positivity
        calc Real.sqrt u / Real.sqrt (2 * c * Real.exp 1) * M ^ (1 / u)
            ≤ Real.sqrt u / Real.sqrt (2 * c * Real.exp 1) * max 1 M :=
              mul_le_mul_of_nonneg_left this h2
          _ = _ := by ring

lemma eLpNorm_lin (N : ℕ) (w : Fin N → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun x : Vec N => ∑ c, x c * w c) q (gaussVec N) =
      ENNReal.ofReal (Real.sqrt (∑ c, w c ^ 2)) * eLpNorm id q (gaussianReal 0 1) := by
  set wv : Vec N := WithLp.toLp 2 w with hwv
  set L : StrongDual ℝ (Vec N) := innerSL ℝ wv with hL
  have hfun : (fun x : Vec N => ∑ c, x c * w c) = ⇑L := by
    funext x
    simp [hL, hwv, PiLp.inner_apply, mul_comm]
  have hnorm : ‖wv‖ = Real.sqrt (∑ c, w c ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [hwv]
  have hmap : (gaussVec N).map L = (gaussianReal 0 1).map (fun x => ‖wv‖ * x) := by
    rw [IsGaussian.map_eq_gaussianReal L, gaussianReal_map_const_mul]
    unfold gaussVec
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, hL, innerSL_apply_norm]
    congr 1
    · simp
    · ext; simp
  rw [hfun, ← Function.id_comp ⇑L, ← eLpNorm_map_measure (by fun_prop) (by fun_prop), hmap,
    eLpNorm_map_measure (by fun_prop) (by fun_prop)]
  have : (id ∘ fun x : ℝ => ‖wv‖ * x) = ‖wv‖ • (id : ℝ → ℝ) := by funext x; simp
  rw [this, eLpNorm_const_smul, hnorm, Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]

lemma lintegral_eq_eLpNorm_rpow {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (p : ℝ) (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (hf x)]

lemma gv (N : ℕ) {ι : Type} [Fintype ι] (W : Fin N → ι → ℝ) (p : ℝ) (hp : 1 ≤ p) :
    ∫⁻ x, ENNReal.ofReal (∑ j, (∑ c, x c * W c j) ^ 2) ^ p ∂(gaussVec N) ≤
      (eLpNorm id (ENNReal.ofReal (2 * p)) (gaussianReal 0 1) ^ 2 *
        ENNReal.ofReal (∑ c, ∑ j, W c j ^ 2)) ^ p := by
  have hp0 : 0 < p := by linarith
  rw [lintegral_eq_eLpNorm_rpow _ _ (fun x => by positivity) p hp0]
  refine ENNReal.rpow_le_rpow ?_ hp0.le
  set κ := eLpNorm id (ENNReal.ofReal (2 * p)) (gaussianReal 0 1)
  have hsum : (fun x : Vec N => ∑ j, (∑ c, x c * W c j) ^ 2) =
      ∑ j, (fun x : Vec N => (∑ c, x c * W c j) ^ 2) := by
    funext x; simp
  have hmeas : ∀ j ∈ (Finset.univ : Finset ι),
      AEStronglyMeasurable (fun x : Vec N => (∑ c, x c * W c j) ^ 2) (gaussVec N) :=
    fun j _ => by fun_prop
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
  rw [hsum]
  refine (eLpNorm_sum_le hmeas hp1).trans ?_
  have hterm : ∀ j, eLpNorm (fun x : Vec N => (∑ c, x c * W c j) ^ 2) (ENNReal.ofReal p)
      (gaussVec N) = κ ^ 2 * ENNReal.ofReal (∑ c, W c j ^ 2) := by
    intro j
    have h1 : (fun x : Vec N => (∑ c, x c * W c j) ^ 2) =
        fun x => ‖∑ c, x c * W c j‖ ^ (2 : ℝ) := by
      funext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [h1, eLpNorm_norm_rpow _ (by norm_num), ← ENNReal.ofReal_mul (by linarith),
      show p * 2 = 2 * p by ring, eLpNorm_lin, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt (by positivity), mul_comm, ENNReal.rpow_two]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),
    Finset.sum_comm]

/-- Squared norm of the vector-valued multilinear form. -/
def F {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin r → Fin N) → ι → ℝ) (X : Fin r → Vec N) : ℝ :=
  ∑ j, (∑ idx, A idx j * ∏ i, X i (idx i)) ^ 2

def hsq {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin r → Fin N) → ι → ℝ) : ℝ :=
  ∑ idx, ∑ j, A idx j ^ 2

lemma F_nonneg {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin r → Fin N) → ι → ℝ)
    (X : Fin r → Vec N) : 0 ≤ F A X := by unfold F; positivity

lemma hsq_nonneg {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin r → Fin N) → ι → ℝ) :
    0 ≤ hsq A := by unfold hsq; positivity

lemma measurable_F {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin r → Fin N) → ι → ℝ) :
    Measurable (F A) := by
  unfold F; fun_prop

lemma sum_cons {N r : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (r + 1) → Fin N) → M) :
    ∑ idx, f idx = ∑ c, ∑ idx' : Fin r → Fin N, f (Fin.cons c idx') := by
  rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
  rfl

lemma F_cons {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin (r + 1) → Fin N) → ι → ℝ)
    (x0 : Vec N) (X' : Fin r → Vec N) :
    F A (Fin.cons x0 X' : Fin (r + 1) → Vec N) =
      ∑ j, (∑ c, x0 c * (∑ idx' : Fin r → Fin N,
        A (Fin.cons c idx') j * ∏ i, X' i (idx' i))) ^ 2 := by
  unfold F
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [sum_cons]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

def A' {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin (r + 1) → Fin N) → ι → ℝ) :
    (Fin r → Fin N) → (Fin N × ι) → ℝ :=
  fun idx' cj => A (Fin.cons cj.1 idx') cj.2

lemma F_A' {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin (r + 1) → Fin N) → ι → ℝ)
    (X' : Fin r → Vec N) :
    F (A' A) X' = ∑ c, ∑ j, (∑ idx' : Fin r → Fin N,
        A (Fin.cons c idx') j * ∏ i, X' i (idx' i)) ^ 2 := by
  unfold F A'
  rw [Fintype.sum_prod_type]

lemma hsq_A' {N r : ℕ} {ι : Type} [Fintype ι] (A : (Fin (r + 1) → Fin N) → ι → ℝ) :
    hsq (A' A) = hsq A := by
  unfold hsq A'
  rw [sum_cons (M := ℝ) (fun idx : Fin (r + 1) → Fin N => ∑ j, A idx j ^ 2)]
  simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma symm_piFinSuccAbove_zero {N r : ℕ} (z : Vec N × (Fin r → Vec N)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Vec N) 0).symm z =
      (Fin.cons z.1 z.2 : Fin (r + 1) → Vec N) := by
  simp [MeasurableEquiv.piFinSuccAbove]
  rfl

theorem mb (N : ℕ) (p : ℝ) (hp : 1 ≤ p) : ∀ (r : ℕ) (ι : Type) [Fintype ι]
    (A : (Fin r → Fin N) → ι → ℝ),
    ∫⁻ X, ENNReal.ofReal (F A X) ^ p ∂(Measure.pi fun _ : Fin r => gaussVec N) ≤
      ((eLpNorm id (ENNReal.ofReal (2 * p)) (gaussianReal 0 1) ^ 2) ^ r *
        ENNReal.ofReal (hsq A)) ^ p := by
  have hp0 : 0 < p := by linarith
  set κ := eLpNorm id (ENNReal.ofReal (2 * p)) (gaussianReal 0 1)
  intro r
  induction r with
  | zero =>
    intro ι _ A
    have hF : ∀ X : Fin 0 → Vec N, F A X = hsq A := by
      intro X
      unfold F hsq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_unique, Fintype.sum_unique]
      simp
    simp_rw [hF]
    rw [lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
  | succ r ih =>
    intro ι _ A
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Vec N) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (r + 1) => gaussVec N)
        ((gaussVec N).prod (Measure.pi fun _ : Fin r => gaussVec N)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => gaussVec N) 0
    have hf : Measurable (fun X => ENNReal.ofReal (F A X) ^ p) :=
      (ENNReal.measurable_ofReal.comp (measurable_F A)).pow_const p
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
      lintegral_prod_symm (fun z => ENNReal.ofReal (F A (e.symm z)) ^ p)
        (hf.comp e.symm.measurable).aemeasurable]
    have hes : ∀ z, e.symm z = (Fin.cons z.1 z.2 : Fin (r + 1) → Vec N) :=
      fun z => symm_piFinSuccAbove_zero z
    simp only [hes, F_cons]
    calc ∫⁻ X', ∫⁻ x0, ENNReal.ofReal (∑ j, (∑ c, x0 c * (∑ idx' : Fin r → Fin N,
            A (Fin.cons c idx') j * ∏ i, X' i (idx' i))) ^ 2) ^ p ∂(gaussVec N)
          ∂(Measure.pi fun _ : Fin r => gaussVec N)
        ≤ ∫⁻ X', (κ ^ 2) ^ p * ENNReal.ofReal (F (A' A) X') ^ p
          ∂(Measure.pi fun _ : Fin r => gaussVec N) := by
          refine lintegral_mono fun X' => ?_
          refine (gv N (fun c j => ∑ idx' : Fin r → Fin N,
            A (Fin.cons c idx') j * ∏ i, X' i (idx' i)) p hp).trans (le_of_eq ?_)
          rw [F_A', ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      _ = (κ ^ 2) ^ p * ∫⁻ X', ENNReal.ofReal (F (A' A) X') ^ p
          ∂(Measure.pi fun _ : Fin r => gaussVec N) :=
          lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp (measurable_F _)).pow_const p)
      _ ≤ (κ ^ 2) ^ p * (((κ ^ 2) ^ r * ENNReal.ofReal (hsq (A' A))) ^ p) := by
          gcongr; exact ih _ (A' A)
      _ = ((κ ^ 2) ^ (r + 1) * ENNReal.ofReal (hsq A)) ^ p := by
          rw [hsq_A', ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, pow_succ]
          ring_nf

end VSPSqrt.Lemma36Aux.P1

namespace VSPSqrt.Lemma36Aux

open VSPSqrt VSPSqrt.Lemma36Aux.P1

theorem decoupled_moment : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ),
    2 ≤ u →
    eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
      (Measure.pi fun _ : Fin r => gaussVec N) ≤
    ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)) := by
  obtain ⟨C, hC, hmom⟩ := gauss1_moment
  refine ⟨C, hC, fun N r A u hu => ?_⟩
  set p := u / 2 with hpdef
  have hp : 1 ≤ p := by rw [hpdef]; linarith
  have hp0 : 0 < p := by linarith
  set μ := Measure.pi fun _ : Fin r => gaussVec N
  set f := fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)
  set A1 : (Fin r → Fin N) → Unit → ℝ := fun idx _ => A idx
  have hF : ∀ X, F A1 X = ‖f X‖ ^ (2 : ℝ) := by
    intro X
    simp [F, A1, f, sq_abs]
  have hhsq : hsq A1 = ∑ idx, A idx ^ 2 := by simp [hsq, A1]
  have hsq0 : 0 ≤ ∑ idx, A idx ^ 2 := by positivity
  set κ := eLpNorm id (ENNReal.ofReal (2 * p)) (gaussianReal 0 1)
  have hκ : κ ≤ ENNReal.ofReal (C * Real.sqrt u) := by
    have : 2 * p = u := by rw [hpdef]; ring
    simp only [κ, this]; exact hmom u hu
  have hmb := mb N p hp r Unit A1
  rw [lintegral_eq_eLpNorm_rpow _ _ (F_nonneg A1) p hp0,
    ENNReal.rpow_le_rpow_iff hp0] at hmb
  have hFeq : F A1 = fun X => ‖f X‖ ^ (2 : ℝ) := funext hF
  rw [hFeq, eLpNorm_norm_rpow _ (by norm_num), ← ENNReal.ofReal_mul hp0.le,
    show p * 2 = u by rw [hpdef]; ring] at hmb
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)]
  refine hmb.trans ?_
  have hc0 : 0 ≤ C * Real.sqrt u := by positivity
  change (κ ^ 2) ^ r * _ ≤ _
  calc (κ ^ 2) ^ r * ENNReal.ofReal (hsq A1)
      ≤ (ENNReal.ofReal (C * Real.sqrt u) ^ 2) ^ r * ENNReal.ofReal (∑ idx, A idx ^ 2) := by
        rw [hhsq]; gcongr
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
          Real.sq_sqrt hsq0,
          ENNReal.ofReal_mul (p := ((C * Real.sqrt u) ^ r) ^ 2) (by positivity), ← pow_mul,
          ← pow_mul, mul_comm r 2, ENNReal.ofReal_pow hc0]

end VSPSqrt.Lemma36Aux



namespace VSPSqrt.Lemma36Aux.P2
open VSPSqrt

lemma pi_eq_infinitePi {ι : Type*} [Fintype ι] {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ = Measure.infinitePi μ := by
  classical
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  have : Set.pi (↑s) t = Set.univ.pi (fun i => if i ∈ s then t i else Set.univ) := by
    ext x; simp only [Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies]
    constructor
    · intro h i; split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi; simpa [hi] using h i
  rw [this, Measure.pi_pi]
  simp_rw [apply_ite (fun S => μ _ S), measure_univ]
  exact Fintype.prod_ite_mem s (fun i => μ i (t i))

lemma pi_map_curry {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : ι × κ => ν).map (MeasurableEquiv.curry ι κ ℝ) =
      Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν := by
  rw [pi_eq_infinitePi, pi_eq_infinitePi, pi_eq_infinitePi]
  exact Measure.infinitePi_map_curry (fun _ _ => ν)

noncomputable def eraw (n : ℕ) (x : Vec (n * n)) : Fin n → Fin n → ℝ :=
  fun a b => x (finProdFinEquiv (a, b))

lemma measurable_eraw (n : ℕ) : Measurable (eraw n) := by
  unfold eraw; fun_prop

lemma map_eraw (n : ℕ) :
    (gaussVec (n * n)).map (eraw n) =
      Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
  rw [gaussVec, ← map_pi_eq_stdGaussian, Measure.map_map (measurable_eraw n) (by fun_prop)]
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => gaussianReal 0 1)
    finProdFinEquiv.symm).map_eq
  have hcomp : eraw n ∘ WithLp.toLp 2 =
      (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ) finProdFinEquiv.symm) := by
    funext x a b
    simp [eraw, MeasurableEquiv.coe_curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h1, pi_map_curry]


lemma measurable_symOfRaw (n : ℕ) : Measurable (symOfRaw n) := by
  change Measurable (fun g : Fin n → Fin n → ℝ => fun i j => symOfRaw n g i j)
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  by_cases hij : i = j
  · simp only [symOfRaw, hij, if_true]
    exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply j))
  · by_cases hlt : i < j
    · simp only [symOfRaw, hij, hlt, if_false, if_true]
      exact (measurable_pi_apply j).comp (measurable_pi_apply i)
    · simp only [symOfRaw, hij, hlt, if_false]
      exact (measurable_pi_apply i).comp (measurable_pi_apply j)

section AllLp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def AllLp (P : Measure Ω) (f : Ω → ℂ) : Prop := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p P

lemma holder_two (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

lemma AllLp.mul {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x * g x) := by
  intro p hp
  have h2 : (2 * p) ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have := holder_two p
  exact (hg (2 * p) h2).mul' (hf (2 * p) h2)

lemma AllLp.add {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x + g x) := fun p hp => (hf p hp).add (hg p hp)

lemma AllLp.const_mul {f : Ω → ℂ} (hf : AllLp P f) (c : ℂ) :
    AllLp P (fun x => c * f x) := fun p hp => (hf p hp).const_mul c

lemma AllLp.const [IsFiniteMeasure P] (c : ℂ) : AllLp P (fun _ => c) :=
  fun _ _ => memLp_const c

lemma AllLp.prod [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, AllLp P (f i)) : AllLp P (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllLp.const (P := P) 1
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma AllLp.integrable {f : Ω → ℂ} (hf : AllLp P f) : Integrable f P :=
  memLp_one_iff_integrable.1 (hf 1 ENNReal.one_ne_top)

end AllLp

instance instP2ProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instP2GaussGauss (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma allLp_coord (N : ℕ) (n : Fin N) : AllLp (gaussVec N) (fun v => ((v n : ℝ) : ℂ)) := by
  intro p hp
  have := IsGaussian.memLp_dual (gaussVec N) (EuclideanSpace.proj n) p hp
  exact this.ofReal

lemma integrable_herm_integrand {N k : ℕ} (x : Vec N) (m : Fin k → Fin N) :
    Integrable (fun z : Vec N => ∏ j, ((x (m j) : ℂ) + I * (z (m j) : ℂ))) (gaussVec N) :=
  (AllLp.prod _ fun j _ => (AllLp.const _).add ((allLp_coord N (m j)).const_mul I)).integrable

end VSPSqrt.Lemma36Aux.P2

namespace VSPSqrt.Lemma36Aux
open VSPSqrt

noncomputable def rawMap (n : ℕ) (x : Vec (n * n)) : Mat n :=
  symOfRaw n (fun a b => x (finProdFinEquiv (a, b)))

lemma measurable_rawMap (n : ℕ) : Measurable (rawMap n) :=
  (P2.measurable_symOfRaw n).comp (P2.measurable_eraw n)

lemma goe_eq_map (n : ℕ) : goe n = (gaussVec (n * n)).map (rawMap n) := by
  have : rawMap n = symOfRaw n ∘ P2.eraw n := rfl
  rw [this, ← Measure.map_map (P2.measurable_symOfRaw n) (P2.measurable_eraw n), P2.map_eraw]
  rfl

noncomputable def Wc (n : ℕ) (ab : Fin n × Fin n) (c : Fin (n * n)) : ℝ :=
  if ab.1 = ab.2 then (if c = finProdFinEquiv (ab.1, ab.1) then Real.sqrt 2 else 0)
  else if ab.1 < ab.2 then (if c = finProdFinEquiv ab then 1 else 0)
  else (if c = finProdFinEquiv (ab.2, ab.1) then 1 else 0)

lemma P2.rawMap_apply (n : ℕ) (x : Vec (n * n)) (a b : Fin n) :
    rawMap n x a b = ∑ c, Wc n (a, b) c * x c := by
  unfold rawMap symOfRaw Wc
  dsimp only
  split_ifs <;> simp

lemma goeHerm_rawMap (n k : ℕ) (x : Vec (n * n)) (ℓ : Fin k → Fin n × Fin n) :
    goeHermiteTensor n k (rawMap n x) ℓ =
      ∑ m : Fin k → Fin (n * n), (∏ j, (Wc n (ℓ j) (m j) : ℂ)) * hermiteTensor (n * n) k x m := by
  unfold goeHermiteTensor
  have hmeas : Measurable (fun G : Mat n =>
      ∏ j, (((rawMap n x (ℓ j).1 (ℓ j).2 : ℝ) : ℂ) + I * ((G (ℓ j).1 (ℓ j).2 : ℝ) : ℂ))) := by
    refine Finset.measurable_prod _ fun j _ => measurable_const.add (measurable_const.mul
      (Complex.measurable_ofReal.comp ?_))
    exact (measurable_pi_apply (ℓ j).2).comp (measurable_pi_apply (ℓ j).1)
  rw [goe_eq_map, integral_map (measurable_rawMap n).aemeasurable hmeas.aestronglyMeasurable]
  have key : ∀ z : Vec (n * n),
      ∏ j, (((rawMap n x (ℓ j).1 (ℓ j).2 : ℝ) : ℂ) + I * ((rawMap n z (ℓ j).1 (ℓ j).2 : ℝ) : ℂ)) =
        ∑ m : Fin k → Fin (n * n), (∏ j, (Wc n (ℓ j) (m j) : ℂ)) *
          ∏ j, ((x (m j) : ℂ) + I * (z (m j) : ℂ)) := by
    intro z
    have h1 : ∀ j, (((rawMap n x (ℓ j).1 (ℓ j).2 : ℝ) : ℂ) + I * ((rawMap n z (ℓ j).1 (ℓ j).2 : ℝ) : ℂ))
        = ∑ c, (Wc n (ℓ j) c : ℂ) * ((x c : ℂ) + I * (z c : ℂ)) := by
      intro j
      rw [P2.rawMap_apply, P2.rawMap_apply]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    simp_rw [h1, Fintype.prod_sum, ← Finset.prod_mul_distrib]
  simp_rw [key]
  rw [integral_finsetSum _ (fun m _ => (P2.integrable_herm_integrand x m).const_mul _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul]
  rfl

lemma P2.schur {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℂ) (x : β → ℂ) (C1 C2 : ℝ)
    (h1 : ∀ a, ∑ b, ‖m a b‖ ≤ C1) (h2 : ∀ b, ∑ a, ‖m a b‖ ≤ C2) (hC1 : 0 ≤ C1) :
    ∑ a, ‖∑ b, m a b * x b‖ ^ 2 ≤ C1 * C2 * ∑ b, ‖x b‖ ^ 2 := by
  have step : ∀ a, ‖∑ b, m a b * x b‖ ^ 2 ≤ C1 * ∑ b, ‖m a b‖ * ‖x b‖ ^ 2 := by
    intro a
    have e1 : ‖∑ b, m a b * x b‖ ≤ ∑ b, ‖m a b‖ * ‖x b‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    have e2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset β)
      (r := fun b => ‖m a b‖ * ‖x b‖) (f := fun b => ‖m a b‖) (g := fun b => ‖m a b‖ * ‖x b‖ ^ 2)
      (fun b _ => norm_nonneg _) (fun b _ => by positivity) (fun b _ => by ring_nf; rfl)
    calc ‖∑ b, m a b * x b‖ ^ 2 ≤ (∑ b, ‖m a b‖ * ‖x b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) e1 2
      _ ≤ (∑ b, ‖m a b‖) * ∑ b, ‖m a b‖ * ‖x b‖ ^ 2 := e2
      _ ≤ C1 * ∑ b, ‖m a b‖ * ‖x b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h1 a) (Finset.sum_nonneg fun b _ => by positivity)
  calc ∑ a, ‖∑ b, m a b * x b‖ ^ 2 ≤ ∑ a, C1 * ∑ b, ‖m a b‖ * ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => step a
    _ = C1 * ∑ b, (∑ a, ‖m a b‖) * ‖x b‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ C1 * ∑ b, C2 * ‖x b‖ ^ 2 := by
        gcongr with b
        exact h2 b
    _ = C1 * C2 * ∑ b, ‖x b‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

lemma P2.sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma P2.row_W (n : ℕ) (ab : Fin n × Fin n) : ∑ c, |Wc n ab c| ≤ 3 / 2 := by
  unfold Wc
  split_ifs
  · simp only [apply_ite (fun t : ℝ => |t|), abs_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact P2.sqrt_two_le
  · simp only [apply_ite (fun t : ℝ => |t|), abs_zero, abs_one, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]; norm_num
  · simp only [apply_ite (fun t : ℝ => |t|), abs_zero, abs_one, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]; norm_num

lemma P2.abs_W_le (n : ℕ) (ab : Fin n × Fin n) (c : Fin (n * n)) :
    |Wc n ab c| ≤ (if ab = finProdFinEquiv.symm c then Real.sqrt 2 else 0) +
      (if ab = (finProdFinEquiv.symm c).swap then 1 else 0) := by
  obtain ⟨a, b⟩ := ab
  have hs : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hnn : 0 ≤ (if (a, b) = finProdFinEquiv.symm c then Real.sqrt 2 else 0) := by
    split_ifs <;> simp [hs]
  have hnn2 : (0 : ℝ) ≤ (if (a, b) = (finProdFinEquiv.symm c).swap then 1 else 0) := by
    split_ifs <;> simp
  clear hnn hnn2
  obtain ⟨⟨p1, p2⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Wc, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    Prod.swap_prod_mk]
  split_ifs <;> (try simp only [abs_zero, abs_one, abs_of_nonneg hs]) <;> (try linarith)
  all_goals (exfalso; grind)

lemma P2.col_W (n : ℕ) (c : Fin (n * n)) : ∑ ab, |Wc n ab c| ≤ 5 / 2 := by
  calc ∑ ab, |Wc n ab c| ≤ ∑ ab, ((if ab = finProdFinEquiv.symm c then Real.sqrt 2 else 0) +
      (if ab = (finProdFinEquiv.symm c).swap then 1 else 0)) :=
        Finset.sum_le_sum fun ab _ => P2.abs_W_le n ab c
    _ = Real.sqrt 2 + 1 := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ 5 / 2 := by linarith [P2.sqrt_two_le]

lemma schur_W (n k : ℕ) (V : (Fin k → Fin n × Fin n) → ℂ) :
    ∑ m : Fin k → Fin (n * n), ‖∑ ℓ, V ℓ * ∏ j, (Wc n (ℓ j) (m j) : ℂ)‖ ^ 2 ≤
      4 ^ k * ∑ ℓ, ‖V ℓ‖ ^ 2 := by
  have h := P2.schur (fun (m : Fin k → Fin (n * n)) (ℓ : Fin k → Fin n × Fin n) =>
      ∏ j, (Wc n (ℓ j) (m j) : ℂ)) V ((5 / 2) ^ k) ((3 / 2) ^ k) ?_ ?_ (by positivity)
  · simp_rw [mul_comm (V _)]
    refine h.trans ?_
    gcongr
    rw [← mul_pow]; gcongr; norm_num
  · intro m
    simp_rw [norm_prod, Complex.norm_real, Real.norm_eq_abs]
    rw [← Fintype.prod_sum (fun j ab => |Wc n ab (m j)|)]
    calc ∏ j, ∑ ab, |Wc n ab (m j)| ≤ ∏ _j : Fin k, (5 / 2 : ℝ) :=
          Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            fun j _ => P2.col_W n (m j)
      _ = (5 / 2) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro ℓ
    simp_rw [norm_prod, Complex.norm_real, Real.norm_eq_abs]
    rw [← Fintype.prod_sum (fun j c => |Wc n (ℓ j) c|)]
    calc ∏ j, ∑ c, |Wc n (ℓ j) c| ≤ ∏ _j : Fin k, (3 / 2 : ℝ) :=
          Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            fun j _ => P2.row_W n (ℓ j)
      _ = (3 / 2) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end VSPSqrt.Lemma36Aux




namespace VSPSqrt.Lemma36Aux.P3

open VSPSqrt

lemma measurable_symOfRawP3 (n : ℕ) : Measurable (symOfRaw n) := by
  change Measurable (fun g : Fin n → Fin n → ℝ => fun i j => symOfRaw n g i j)
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  by_cases hij : i = j
  · simp only [symOfRaw, hij, if_true]
    exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply j))
  · by_cases hlt : i < j
    · simp only [symOfRaw, hij, hlt, if_false, if_true]
      exact (measurable_pi_apply j).comp (measurable_pi_apply i)
    · simp only [symOfRaw, hij, hlt, if_false]
      exact (measurable_pi_apply i).comp (measurable_pi_apply j)

instance instP3ProbGoe (n : ℕ) : IsProbabilityMeasure (goe n) :=
  Measure.isProbabilityMeasure_map (measurable_symOfRawP3 n).aemeasurable

instance instP3ProbGaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance


/-- Multi-indices of order `2k` as `k` pairs. -/
def pairEquivP3 (n k : ℕ) : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) where
  toFun := pairIdx
  invFun f m := if m.1 % 2 = 0 then (f ⟨m.1 / 2, by omega⟩).1 else (f ⟨m.1 / 2, by omega⟩).2
  left_inv i := by
    funext m
    simp only [pairIdx]
    split_ifs with h
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega
  right_inv f := by
    funext j
    have h1 : (2 * j.1) % 2 = 0 := by omega
    have h2 : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
    have e1 : (⟨2 * j.1 / 2, by omega⟩ : Fin k) = j := Fin.ext (by simp)
    have e2 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by simp; omega)
    simp only [pairIdx, h1, h2, if_true, if_false, e1, e2]

/-- Precomposition with a permutation. -/
def compPerm (n r : ℕ) (σ : Equiv.Perm (Fin r)) : (Fin r → Fin n) ≃ (Fin r → Fin n) where
  toFun i := i ∘ σ
  invFun i := i ∘ σ.symm
  left_inv i := by funext m; simp
  right_inv i := by funext m; simp

lemma integrable_J (n k : ℕ) (B : Set (Mat n))
    (hG : ∀ ℓ, Integrable (fun G => goeHermiteTensor n k G ℓ) (goe n))
    (i : Fin (2 * k) → Fin n) :
    Integrable (fun G => Jsym n k (goeHermiteTensor n k G) i) ((goe n).restrict B) := by
  unfold Jsym
  exact ((integrable_finsetSum _ fun σ _ => hG _).const_mul _).integrableOn

lemma integral_J (n k : ℕ) (B : Set (Mat n))
    (hG : ∀ ℓ, Integrable (fun G => goeHermiteTensor n k G ℓ) (goe n))
    (i : Fin (2 * k) → Fin n) :
    ∫ G in B, Jsym n k (goeHermiteTensor n k G) i ∂(goe n) =
      Jsym n k (fun ℓ => ∫ G in B, goeHermiteTensor n k G ℓ ∂(goe n)) i := by
  unfold Jsym
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hG _).integrableOn]

end VSPSqrt.Lemma36Aux.P3

namespace VSPSqrt.Lemma36Aux

open VSPSqrt

lemma rect_eq (n k : ℕ) (A : Set (Vec n)) (B : Set (Mat n))
    (hHe : ∀ i, Integrable (fun y => hermiteTensor n (2 * k) y i) (gaussVec n))
    (hG : ∀ ℓ, Integrable (fun G => goeHermiteTensor n k G ℓ) (goe n)) :
    ∫ p in A ×ˢ B, Fk k n p.1 p.2 ∂(gaussPair n) =
      ∑ i, (∫ y in A, hermiteTensor n (2 * k) y i ∂(gaussVec n)) *
        Jsym n k (fun ℓ => ∫ G in B, goeHermiteTensor n k G ℓ ∂(goe n)) i := by
  unfold Fk gaussPair
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_prod_mul (fun y => hermiteTensor n (2 * k) y i)
      (fun G => Jsym n k (goeHermiteTensor n k G) i), P3.integral_J n k B hG i]
  · intro i _
    rw [← Measure.prod_restrict]
    exact ((hHe i).restrict (s := A)).mul_prod (P3.integrable_J n k B hG i)

lemma J_contr (n k : ℕ) (w : (Fin k → Fin n × Fin n) → ℂ) :
    ∑ i, ‖Jsym n k w i‖ ^ 2 ≤ ∑ ℓ, ‖w ℓ‖ ^ 2 := by
  set c : ℝ := ((2 * k).factorial : ℝ) with hc
  have hcpos : 0 < c := by positivity
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin (2 * k)))).card = (2 * k).factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hpt : ∀ i : Fin (2 * k) → Fin n, ‖Jsym n k w i‖ ^ 2 ≤
      c⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)), ‖w (pairIdx (i ∘ σ))‖ ^ 2 := by
    intro i
    unfold Jsym
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have h1 : ‖∑ σ : Equiv.Perm (Fin (2 * k)), w (pairIdx (i ∘ σ))‖ ^ 2 ≤
        (∑ σ : Equiv.Perm (Fin (2 * k)), ‖w (pairIdx (i ∘ σ))‖) ^ 2 := by
      gcongr; exact norm_sum_le _ _
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin (2 * k)))))
      (f := fun σ => ‖w (pairIdx (i ∘ σ))‖)
    rw [hcard] at h2
    have h3 : ‖∑ σ : Equiv.Perm (Fin (2 * k)), w (pairIdx (i ∘ σ))‖ ^ 2 ≤
        c * ∑ σ : Equiv.Perm (Fin (2 * k)), ‖w (pairIdx (i ∘ σ))‖ ^ 2 := by
      rw [hc]; exact_mod_cast h1.trans h2
    calc (((2 * k).factorial : ℕ) : ℝ)⁻¹ ^ 2 *
          ‖∑ σ : Equiv.Perm (Fin (2 * k)), w (pairIdx (i ∘ σ))‖ ^ 2
        ≤ c⁻¹ ^ 2 * (c * ∑ σ : Equiv.Perm (Fin (2 * k)), ‖w (pairIdx (i ∘ σ))‖ ^ 2) := by
          rw [← hc]; gcongr
      _ = c⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)), ‖w (pairIdx (i ∘ σ))‖ ^ 2 := by
          field_simp
  calc ∑ i, ‖Jsym n k w i‖ ^ 2
      ≤ ∑ i : Fin (2 * k) → Fin n,
          c⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)), ‖w (pairIdx (i ∘ σ))‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = c⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)), ∑ i : Fin (2 * k) → Fin n,
          ‖w (pairIdx (i ∘ σ))‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = c⁻¹ * ∑ _σ : Equiv.Perm (Fin (2 * k)), ∑ i : Fin (2 * k) → Fin n,
          ‖w (pairIdx i)‖ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        exact (P3.compPerm n (2 * k) σ).sum_comp (fun i => ‖w (pairIdx i)‖ ^ 2)
    _ = ∑ i : Fin (2 * k) → Fin n, ‖w (pairIdx i)‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, hc, inv_mul_cancel₀ (by positivity), one_mul]
    _ = ∑ ℓ, ‖w ℓ‖ ^ 2 :=
        (P3.pairEquivP3 n k).sum_comp (fun ℓ => ‖w ℓ‖ ^ 2)

end VSPSqrt.Lemma36Aux

namespace VSPSqrt.Lemma36Aux

open VSPSqrt

namespace Main

/-- Law of the normalized sum (copied from the solution of Lemma 6.5). -/
lemma map_sum_eq (N r : ℕ) (hr : 1 ≤ r) :
    (Measure.pi (fun _ : Fin r => gaussVec N)).map
      (fun X : Fin r → Vec N => (Real.sqrt r)⁻¹ • ∑ i, X i) = gaussVec N := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ X : Fin r → Vec N,
      cexp (((inner ℝ ((Real.sqrt r)⁻¹ • ∑ i, X i) t : ℝ) : ℂ) * I) =
        ∏ i, cexp (((inner ℝ (X i) ((Real.sqrt r)⁻¹ • t) : ℝ) : ℂ) * I) := by
    intro X
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 3
    rw [real_inner_smul_left, sum_inner, Finset.mul_sum]
    simp_rw [real_inner_smul_right]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod
    (f := fun _ x => cexp (((inner ℝ x ((Real.sqrt r)⁻¹ • t) : ℝ) : ℂ) * I))]
  simp only [← charFun_apply, gaussVec, charFun_stdGaussian, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  push_cast
  rw [mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr'.le]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  push_cast
  field_simp

lemma sm_herm (N r : ℕ) (idx : Fin r → Fin N) :
    StronglyMeasurable (fun y : Vec N => hermiteTensor N r y idx) := by
  unfold hermiteTensor
  refine StronglyMeasurable.integral_prod_right (f := fun (y z : Vec N) =>
    ∏ j, ((y (idx j) : ℂ) + I * (z (idx j) : ℂ))) ?_
  apply Continuous.stronglyMeasurable
  fun_prop

lemma sm_hermSum (N r : ℕ) (A : (Fin r → Fin N) → ℂ) :
    StronglyMeasurable (fun y : Vec N => ∑ idx, A idx * hermiteTensor N r y idx) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun idx _ => ?_
  exact (sm_herm N r idx).const_mul _

/-- Hermite moment bound. -/
lemma hermite_moment {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (N r : ℕ) (hr : 1 ≤ r) (A : (Fin r → Fin N) → ℝ) (u : ℝ) (hu : 2 ≤ u) :
    eLpNorm (fun y : Vec N => ∑ idx, (A idx : ℂ) * hermiteTensor N r y idx) (ENNReal.ofReal u)
      (gaussVec N) ≤
    ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)) := by
  have hmeas : AEStronglyMeasurable
      (fun y : Vec N => ∑ idx, (A idx : ℂ) * hermiteTensor N r y idx)
      ((Measure.pi (fun _ : Fin r => gaussVec N)).map
        (fun X : Fin r → Vec N => (Real.sqrt r)⁻¹ • ∑ i, X i)) :=
    (sm_hermSum N r (fun idx => (A idx : ℂ))).aestronglyMeasurable
  have h1 := eLpNorm_map_measure (p := ENNReal.ofReal u) hmeas (by fun_prop)
  rw [map_sum_eq N r hr] at h1
  rw [h1]
  refine ((VSPSqrt.lemma_6_5 N r hr).2.1 A u (by linarith)).trans ?_
  gcongr
  exact hC0 N r A u hu


/-- Hölder plus the Hermite moment bound, for a complex test tensor. -/
lemma vl_enorm {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (hC0pos : 0 < C0)
    (N r : ℕ) (hr : 1 ≤ r) (V : (Fin r → Fin N) → ℂ) (A' : Set (Vec N)) (u : ℝ) (hu : 2 ≤ u) :
    ‖∫ y in A', ∑ idx, V idx * hermiteTensor N r y idx ∂(gaussVec N)‖ₑ ≤
      gaussVec N A' ^ (1 - 1 / u) * (ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
        ENNReal.ofReal (2 * ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, ‖V idx‖ ^ 2)))) := by
  set f : Vec N → ℂ := fun y => ∑ idx, V idx * hermiteTensor N r y idx with hf
  set fre : Vec N → ℂ := fun y => ∑ idx, (((V idx).re : ℝ) : ℂ) * hermiteTensor N r y idx
  set fim : Vec N → ℂ := fun y => ∑ idx, (((V idx).im : ℝ) : ℂ) * hermiteTensor N r y idx
  have hsplit : f = fre + fun y => I * fim y := by
    funext y
    simp only [hf, fre, fim, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    conv_lhs => rw [← Complex.re_add_im (V idx)]
    ring
  have hu0 : 0 < u := by linarith
  have hu1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have smf : StronglyMeasurable f := sm_hermSum N r V
  have smre : StronglyMeasurable fre := sm_hermSum N r _
  have smim : StronglyMeasurable fim := sm_hermSum N r _
  -- Hölder on A'
  have step1 : ‖∫ y in A', f y ∂(gaussVec N)‖ₑ ≤
      eLpNorm f (ENNReal.ofReal u) (gaussVec N) * gaussVec N A' ^ (1 - 1 / u) := by
    refine (enorm_integral_le_lintegral_enorm (μ := (gaussVec N).restrict A') f).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hu1 smf.aestronglyMeasurable).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal hu0.le, div_one]
    gcongr
    exact Measure.restrict_le_self
  have step2 : eLpNorm f (ENNReal.ofReal u) (gaussVec N) ≤
      eLpNorm fre (ENNReal.ofReal u) (gaussVec N) + eLpNorm fim (ENNReal.ofReal u) (gaussVec N) := by
    rw [hsplit]
    refine (eLpNorm_add_le smre.aestronglyMeasurable
      (smim.const_mul I).aestronglyMeasurable hu1).trans ?_
    gcongr
    refine le_of_eq (eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun y => ?_))
    simp
  have hre := hermite_moment hC0 N r hr (fun idx => (V idx).re) u hu
  have him := hermite_moment hC0 N r hr (fun idx => (V idx).im) u hu
  have hH : ∀ g : ℂ → ℝ, (∀ z, |g z| ≤ ‖z‖) →
      Real.sqrt (∑ idx, g (V idx) ^ 2) ≤ Real.sqrt (∑ idx, ‖V idx‖ ^ 2) := by
    intro g hg
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun idx _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg _) 2
  have hX : 0 ≤ (C0 * Real.sqrt u) ^ r := by positivity
  have hre' : eLpNorm fre (ENNReal.ofReal u) (gaussVec N) ≤
      ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
        ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, ‖V idx‖ ^ 2)) := by
    refine hre.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hH (fun z => z.re) Complex.abs_re_le_norm) hX)) _)
  have him' : eLpNorm fim (ENNReal.ofReal u) (gaussVec N) ≤
      ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
        ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, ‖V idx‖ ^ 2)) := by
    refine him.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hH (fun z => z.im) Complex.abs_im_le_norm) hX)) _)
  refine step1.trans ?_
  rw [mul_comm]
  gcongr
  refine step2.trans ((add_le_add hre' him').trans (le_of_eq ?_))
  rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring


lemma pow_eq_sq_rpow {x : ℝ} (hx : 0 ≤ x) (r : ℕ) : x ^ r = (x ^ 2) ^ ((r : ℝ) / 2) := by
  calc x ^ r = x ^ (r : ℝ) := (Real.rpow_natCast x r).symm
    _ = x ^ ((2 : ℝ) * ((r : ℝ) / 2)) := by ring_nf
    _ = (x ^ (2 : ℝ)) ^ ((r : ℝ) / 2) := Real.rpow_mul hx _ _
    _ = (x ^ 2) ^ ((r : ℝ) / 2) := by rw [Real.rpow_two]

lemma real_choice {C0 g : ℝ} (hC0 : 0 < C0) (hg0 : 0 < g) (hg1 : g ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    let a := Real.log (1 / g)
    let u := max 2 (a / r)
    g ^ (1 - 1 / u) * ((r : ℝ) ^ ((r : ℝ) / 2) * (C0 * Real.sqrt u) ^ r) ≤
      g * (2 * Real.exp 2 * C0 ^ 2 * (a + r)) ^ ((r : ℝ) / 2) := by
  intro a u
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : 0 ≤ a := by
    simp only [a, one_div, Real.log_inv]; linarith [Real.log_nonpos hg0.le hg1]
  have hu2 : 2 ≤ u := le_max_left _ _
  have hu0 : 0 < u := by linarith
  have hau : a / u ≤ r := by
    rw [div_le_iff₀ hu0]
    have : a / r ≤ u := le_max_right _ _
    rw [div_le_iff₀ hr0] at this; linarith
  have hgpow : g ^ (1 - 1 / u) = g * Real.exp (a / u) := by
    have hlog : Real.log g = -a := by simp [a, Real.log_inv]
    rw [Real.rpow_sub hg0, Real.rpow_one, Real.rpow_def_of_pos hg0, hlog, div_eq_mul_inv,
      ← Real.exp_neg]
    congr 2; ring
  have hexp : Real.exp (a / u) ≤ (Real.exp 2) ^ ((r : ℝ) / 2) := by
    rw [← Real.exp_mul]; exact Real.exp_le_exp.2 (by linarith)
  have hsq : (C0 * Real.sqrt u) ^ r = (C0 ^ 2 * u) ^ ((r : ℝ) / 2) := by
    rw [pow_eq_sq_rpow (by positivity), mul_pow, Real.sq_sqrt hu0.le]
  have hru : (r : ℝ) * u ≤ 2 * (a + r) := by
    have : (r : ℝ) * u = max (2 * (r : ℝ)) a := by
      simp only [u]
      rw [mul_max_of_nonneg _ _ hr0.le, mul_div_cancel₀ _ hr0.ne', mul_comm]
    rw [this]; exact max_le (by linarith) (by linarith)
  rw [hgpow, hsq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hg0.le
  calc Real.exp (a / u) * ((r : ℝ) ^ ((r : ℝ) / 2) * (C0 ^ 2 * u) ^ ((r : ℝ) / 2))
      ≤ (Real.exp 2) ^ ((r : ℝ) / 2) * ((r : ℝ) ^ ((r : ℝ) / 2) * (C0 ^ 2 * u) ^ ((r : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.exp 2 * r * (C0 ^ 2 * u)) ^ ((r : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    _ ≤ (2 * Real.exp 2 * C0 ^ 2 * (a + r)) ^ ((r : ℝ) / 2) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        have he : 0 < Real.exp 2 * C0 ^ 2 := by positivity
        nlinarith


lemma toReal_pos_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Set α) (h : 0 < μ S) : 0 < (μ S).toReal ∧ (μ S).toReal ≤ 1 :=
  ⟨ENNReal.toReal_pos h.ne' (measure_ne_top _ _),
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := S))⟩

lemma vl_real {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (hC0pos : 0 < C0)
    (N r : ℕ) (hr : 1 ≤ r) (V : (Fin r → Fin N) → ℂ) (A' : Set (Vec N))
    (hpos : 0 < gaussVec N A') :
    ‖∫ y in A', ∑ idx, V idx * hermiteTensor N r y idx ∂(gaussVec N)‖ ≤
      2 * Real.sqrt (∑ idx, ‖V idx‖ ^ 2) * ((gaussVec N A').toReal *
        (2 * Real.exp 2 * C0 ^ 2 * (Real.log (1 / (gaussVec N A').toReal) + r)) ^
          ((r : ℝ) / 2)) := by
  obtain ⟨hg0, hg1⟩ := toReal_pos_le_one (gaussVec N) A' hpos
  set g := (gaussVec N A').toReal with hgdef
  have hγ : gaussVec N A' = ENNReal.ofReal g := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  set u := max 2 (Real.log (1 / g) / r) with hu
  have hu2 : 2 ≤ u := le_max_left _ _
  have h := vl_enorm hC0 hC0pos N r hr V A' u hu2
  have hX : 0 ≤ (C0 * Real.sqrt u) ^ r := by positivity
  have hH : 0 ≤ Real.sqrt (∑ idx, ‖V idx‖ ^ 2) := Real.sqrt_nonneg _
  rw [hγ, ENNReal.ofReal_rpow_of_pos hg0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine h.trans ?_
  have hc := real_choice hC0pos hg0 hg1 r hr
  simp only at hc
  calc g ^ (1 - 1 / u) * ((r : ℝ) ^ ((r : ℝ) / 2) *
        (2 * ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, ‖V idx‖ ^ 2))))
      = 2 * Real.sqrt (∑ idx, ‖V idx‖ ^ 2) *
          (g ^ (1 - 1 / u) * ((r : ℝ) ^ ((r : ℝ) / 2) * (C0 * Real.sqrt u) ^ r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)


lemma integrable_herm {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (N r : ℕ) (hr : 1 ≤ r) (idx : Fin r → Fin N) :
    Integrable (fun y => hermiteTensor N r y idx) (gaussVec N) := by
  have h := hermite_moment hC0 N r hr (fun j => if j = idx then 1 else 0) 2 le_rfl
  have hfun : (fun y : Vec N => ∑ j, (((if j = idx then (1 : ℝ) else 0 : ℝ)) : ℂ) *
      hermiteTensor N r y j) = fun y => hermiteTensor N r y idx := by
    funext y
    rw [Finset.sum_eq_single idx (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [hfun] at h
  have hm : MemLp (fun y => hermiteTensor N r y idx) (ENNReal.ofReal 2) (gaussVec N) :=
    ⟨(sm_herm N r idx).aestronglyMeasurable,
      lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
  exact hm.integrable (by simp)

lemma vl_hs {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (hC0pos : 0 < C0)
    (N r : ℕ) (hr : 1 ≤ r) (A' : Set (Vec N)) (hpos : 0 < gaussVec N A') :
    Real.sqrt (∑ idx, ‖∫ y in A', hermiteTensor N r y idx ∂(gaussVec N)‖ ^ 2) ≤
      2 * ((gaussVec N A').toReal *
        (2 * Real.exp 2 * C0 ^ 2 * (Real.log (1 / (gaussVec N A').toReal) + r)) ^
          ((r : ℝ) / 2)) := by
  set w : (Fin r → Fin N) → ℂ := fun idx => ∫ y in A', hermiteTensor N r y idx ∂(gaussVec N)
  set R := (gaussVec N A').toReal *
        (2 * Real.exp 2 * C0 ^ 2 * (Real.log (1 / (gaussVec N A').toReal) + r)) ^
          ((r : ℝ) / 2)
  obtain ⟨hg0, hg1⟩ := toReal_pos_le_one (gaussVec N) A' hpos
  have hR : 0 ≤ R := by
    have : 0 ≤ Real.log (1 / (gaussVec N A').toReal) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hg0.le hg1]
    positivity
  have h := vl_real hC0 hC0pos N r hr (fun idx => (starRingEnd ℂ) (w idx)) A' hpos
  have hswap : ∫ y in A', ∑ idx, (starRingEnd ℂ) (w idx) * hermiteTensor N r y idx ∂(gaussVec N)
      = ∑ idx, (starRingEnd ℂ) (w idx) * w idx := by
    rw [integral_finsetSum _ fun idx _ =>
      ((integrable_herm hC0 N r hr idx).integrableOn.const_mul _)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [integral_const_mul]
  have hS : ∑ idx, (starRingEnd ℂ) (w idx) * w idx = ((∑ idx, ‖w idx‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Complex.conj_mul']
  rw [hswap, hS, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  simp only [Complex.norm_conj] at h
  set S := ∑ idx, ‖w idx‖ ^ 2
  have hS0 : 0 ≤ S := by positivity
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | hpos'
  · rw [← h0]; positivity
  · have : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * (2 * R) := by
      rw [Real.mul_self_sqrt hS0]; linarith
    exact le_of_mul_le_mul_left this hpos'


instance instProbGoe36 (n : ℕ) : IsProbabilityMeasure (goe n) := by
  rw [goe_eq_map]; exact Measure.isProbabilityMeasure_map (measurable_rawMap n).aemeasurable

lemma sm_goeHerm (n k : ℕ) (ℓ : Fin k → Fin n × Fin n) :
    StronglyMeasurable (fun G : Mat n => goeHermiteTensor n k G ℓ) := by
  unfold goeHermiteTensor
  refine StronglyMeasurable.integral_prod_right (f := fun (G G' : Mat n) =>
    ∏ j, ((G (ℓ j).1 (ℓ j).2 : ℂ) + I * (G' (ℓ j).1 (ℓ j).2 : ℂ))) ?_
  apply Measurable.stronglyMeasurable
  have hent : ∀ a b : Fin n, Measurable (fun G : Mat n => G a b) := fun a b =>
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  refine Finset.measurable_fun_prod _ fun j _ => ?_
  refine Measurable.add ?_ (measurable_const.mul ?_)
  · exact Complex.measurable_ofReal.comp ((hent _ _).comp measurable_fst)
  · exact Complex.measurable_ofReal.comp ((hent _ _).comp measurable_snd)

lemma goeHerm_comp_integrable {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (n k : ℕ) (hk : 1 ≤ k) (ℓ : Fin k → Fin n × Fin n) :
    Integrable (fun x => goeHermiteTensor n k (rawMap n x) ℓ) (gaussVec (n * n)) := by
  simp_rw [goeHerm_rawMap]
  exact integrable_finsetSum _ fun m _ => (integrable_herm hC0 (n * n) k hk m).const_mul _

lemma integrable_goeHerm {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (n k : ℕ) (hk : 1 ≤ k) (ℓ : Fin k → Fin n × Fin n) :
    Integrable (fun G => goeHermiteTensor n k G ℓ) (goe n) := by
  have h := goeHerm_comp_integrable hC0 n k hk ℓ
  rw [goe_eq_map]
  exact (integrable_map_measure (by rw [← goe_eq_map]; exact (sm_goeHerm n k ℓ).aestronglyMeasurable)
    (measurable_rawMap n).aemeasurable).2 h

lemma goe_hs {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (hC0pos : 0 < C0)
    (n k : ℕ) (hk : 1 ≤ k) (B : Set (Mat n)) (hB : MeasurableSet B) (hpos : 0 < goe n B) :
    Real.sqrt (∑ ℓ, ‖∫ G in B, goeHermiteTensor n k G ℓ ∂(goe n)‖ ^ 2) ≤
      2 ^ k * (2 * ((goe n B).toReal *
        (2 * Real.exp 2 * C0 ^ 2 * (Real.log (1 / (goe n B).toReal) + k)) ^
          ((k : ℝ) / 2))) := by
  set w : (Fin k → Fin n × Fin n) → ℂ := fun ℓ => ∫ G in B, goeHermiteTensor n k G ℓ ∂(goe n)
  set B' := rawMap n ⁻¹' B
  have hB' : gaussVec (n * n) B' = goe n B := by
    rw [goe_eq_map, Measure.map_apply (measurable_rawMap n) hB]
  set R := (goe n B).toReal *
        (2 * Real.exp 2 * C0 ^ 2 * (Real.log (1 / (goe n B).toReal) + k)) ^ ((k : ℝ) / 2)
  obtain ⟨hg0, hg1⟩ := toReal_pos_le_one (goe n) B hpos
  have hR : 0 ≤ R := by
    have : 0 ≤ Real.log (1 / (goe n B).toReal) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hg0.le hg1]
    positivity
  set V : (Fin k → Fin (n * n)) → ℂ :=
    fun m => ∑ ℓ, (starRingEnd ℂ) (w ℓ) * ∏ j, (Wc n (ℓ j) (m j) : ℂ)
  have h := vl_real hC0 hC0pos (n * n) k hk V B' (by rw [hB']; exact hpos)
  rw [hB'] at h
  have hswap : ∑ ℓ, (starRingEnd ℂ) (w ℓ) * w ℓ =
      ∫ y in B', ∑ m, V m * hermiteTensor (n * n) k y m ∂(gaussVec (n * n)) := by
    have h1 : ∑ ℓ, (starRingEnd ℂ) (w ℓ) * w ℓ =
        ∫ G in B, ∑ ℓ, (starRingEnd ℂ) (w ℓ) * goeHermiteTensor n k G ℓ ∂(goe n) := by
      rw [integral_finsetSum _ fun ℓ _ =>
        ((integrable_goeHerm hC0 n k hk ℓ).integrableOn.const_mul _)]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [integral_const_mul]
    rw [h1]
    have hsm : StronglyMeasurable (fun G : Mat n =>
        ∑ ℓ, (starRingEnd ℂ) (w ℓ) * goeHermiteTensor n k G ℓ) :=
      Finset.stronglyMeasurable_fun_sum _ fun ℓ _ => (sm_goeHerm n k ℓ).const_mul _
    conv_lhs => rw [goe_eq_map]
    rw [setIntegral_map hB (by rw [← goe_eq_map]; exact hsm.aestronglyMeasurable)
      (measurable_rawMap n).aemeasurable]
    refine setIntegral_congr_fun (measurable_rawMap n hB) fun x _ => ?_
    simp only [goeHerm_rawMap, V, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  have hS : ∑ ℓ, (starRingEnd ℂ) (w ℓ) * w ℓ = ((∑ ℓ, ‖w ℓ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Complex.conj_mul']
  rw [← hswap, hS, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  set S := ∑ ℓ, ‖w ℓ‖ ^ 2
  have hS0 : 0 ≤ S := by positivity
  have hV : Real.sqrt (∑ m, ‖V m‖ ^ 2) ≤ 2 ^ k * Real.sqrt S := by
    have := schur_W n k (fun ℓ => (starRingEnd ℂ) (w ℓ))
    simp only [Complex.norm_conj] at this
    calc Real.sqrt (∑ m, ‖V m‖ ^ 2) ≤ Real.sqrt (4 ^ k * S) := Real.sqrt_le_sqrt this
      _ = 2 ^ k * Real.sqrt S := by
        rw [Real.sqrt_mul (by positivity), show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have h2 : S ≤ 2 * (2 ^ k * Real.sqrt S) * R := by
    refine h.trans ?_
    gcongr
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | hpos'
  · rw [← h0]; positivity
  · have : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * (2 ^ k * (2 * R)) := by
      rw [Real.mul_self_sqrt hS0]; linarith
    exact le_of_mul_le_mul_left this hpos'


lemma final_real {C1 gA gB a b X : ℝ} (k : ℕ) (hk : 1 ≤ k) (hC1 : 0 < C1) (hgA : 0 < gA)
    (hgB : 0 < gB) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : X ≤ (2 * (gA * (C1 * (a + ((2 * k : ℕ) : ℝ))) ^ (((2 * k : ℕ) : ℝ) / 2))) *
      (2 ^ k * (2 * (gB * (C1 * (b + k)) ^ ((k : ℝ) / 2))))) :
    (1 / (gA * gB)) * X ≤ (16 * C1 * (a + b + k)) ^ ((3 : ℝ) * k / 2) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set t := C1 * (a + b + k) with ht
  have ht0 : 0 < t := by positivity
  have e1 : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  have h1 : (C1 * (a + ((2 * k : ℕ) : ℝ))) ^ (((2 * k : ℕ) : ℝ) / 2) ≤ 2 ^ k * t ^ (k : ℝ) := by
    rw [e1]
    calc (C1 * (a + ((2 * k : ℕ) : ℝ))) ^ (k : ℝ) ≤ (2 * t) ^ (k : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          push_cast; rw [ht]; nlinarith
      _ = 2 ^ k * t ^ (k : ℝ) := by
          rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_natCast]
  have h2 : (C1 * (b + k)) ^ ((k : ℝ) / 2) ≤ t ^ ((k : ℝ) / 2) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [ht]; nlinarith
  have h3 : t ^ (k : ℝ) * t ^ ((k : ℝ) / 2) = t ^ ((3 : ℝ) * k / 2) := by
    rw [← Real.rpow_add ht0]; ring_nf
  have h4 : (16 * t) ^ ((3 : ℝ) * k / 2) = (4 : ℝ) ^ (3 * k) * t ^ ((3 : ℝ) * k / 2) := by
    rw [Real.mul_rpow (by norm_num) ht0.le]
    congr 1
    rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast]
    push_cast; ring_nf
  have h5 : (4 : ℝ) * 4 ^ k ≤ 4 ^ (3 * k) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow1 : 0 ≤ (C1 * (a + ((2 * k : ℕ) : ℝ))) ^ (((2 * k : ℕ) : ℝ) / 2) := by positivity
  have hpow2 : 0 ≤ (C1 * (b + k)) ^ ((k : ℝ) / 2) := by positivity
  have hX' : X ≤ gA * gB * (4 * 4 ^ k * t ^ ((3 : ℝ) * k / 2)) := by
    refine hX.trans ?_
    rw [← h3]
    have : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [this]
    calc 2 * (gA * (C1 * (a + ((2 * k : ℕ) : ℝ))) ^ (((2 * k : ℕ) : ℝ) / 2)) *
          (2 ^ k * (2 * (gB * (C1 * (b + k)) ^ ((k : ℝ) / 2))))
        ≤ 2 * (gA * (2 ^ k * t ^ (k : ℝ))) * (2 ^ k * (2 * (gB * t ^ ((k : ℝ) / 2)))) := by
          gcongr
      _ = gA * gB * (4 * (2 ^ k * 2 ^ k) * (t ^ (k : ℝ) * t ^ ((k : ℝ) / 2))) := by ring
  rw [show 16 * C1 * (a + b + k) = 16 * t by rw [ht]; ring, h4, one_div,
    inv_mul_le_iff₀ (by positivity)]
  refine hX'.trans ?_
  gcongr

theorem part_i {C0 : ℝ}
    (hC0 : ∀ (N r : ℕ) (A : (Fin r → Fin N) → ℝ) (u : ℝ), 2 ≤ u →
      eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i)) (ENNReal.ofReal u)
        (Measure.pi fun _ : Fin r => gaussVec N) ≤
      ENNReal.ofReal ((C0 * Real.sqrt u) ^ r * Real.sqrt (∑ idx, A idx ^ 2)))
    (hC0pos : 0 < C0) (n k : ℕ) (hk : 1 ≤ k) (A : Set (Vec n)) (B : Set (Mat n))
    (_hA : MeasurableSet A) (hB : MeasurableSet B) (hApos : 0 < gaussVec n A)
    (hBpos : 0 < goe n B) :
    ‖(1 / ((gaussVec n A).toReal * (goe n B).toReal)) •
        ∫ p in A ×ˢ B, Fk k n p.1 p.2 ∂(gaussPair n)‖ ≤
      (16 * (2 * Real.exp 2 * C0 ^ 2) *
        (Real.log (1 / (gaussVec n A).toReal) + Real.log (1 / (goe n B).toReal) + k)) ^
          ((3 : ℝ) * k / 2) := by
  obtain ⟨hgA0, hgA1⟩ := toReal_pos_le_one (gaussVec n) A hApos
  obtain ⟨hgB0, hgB1⟩ := toReal_pos_le_one (goe n) B hBpos
  have ha : 0 ≤ Real.log (1 / (gaussVec n A).toReal) := by
    rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hgA0.le hgA1]
  have hb : 0 ≤ Real.log (1 / (goe n B).toReal) := by
    rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hgB0.le hgB1]
  rw [rect_eq n k A B (fun i => integrable_herm hC0 n (2 * k) (by omega) i)
    (fun ℓ => integrable_goeHerm hC0 n k hk ℓ)]
  set u : (Fin (2 * k) → Fin n) → ℂ := fun i => ∫ y in A, hermiteTensor n (2 * k) y i ∂(gaussVec n)
  set w : (Fin k → Fin n × Fin n) → ℂ := fun ℓ => ∫ G in B, goeHermiteTensor n k G ℓ ∂(goe n)
  have hu := vl_hs hC0 hC0pos n (2 * k) (by omega) A hApos
  have hw := goe_hs hC0 hC0pos n k hk B hB hBpos
  have hJ := Real.sqrt_le_sqrt (J_contr n k w)
  have hCS : ‖∑ i, u i * Jsym n k w i‖ ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖Jsym n k w i‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hX : ‖∑ i, u i * Jsym n k w i‖ ≤ _ :=
    hCS.trans (mul_le_mul hu (hJ.trans hw) (Real.sqrt_nonneg _) (by positivity))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact final_real k hk (by positivity) hgA0 hgB0 ha hb hX


lemma lintegral_eq_eLpNorm_rpow {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (p : ℝ) (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (hf x)]

section Cells

variable {n d : ℕ} (T : RectPartition (Vec n) (Mat n) d)

lemma cellOf_spec (p : Vec n × Mat n) :
    p.1 ∈ T.A (cellOf T p) ∧ p.2 ∈ T.B (cellOf T p) :=
  (T.existsUnique p.1 p.2).exists.choose_spec

lemma preimage_cellOf (i : Fin T.m) : cellOf T ⁻¹' {i} = T.A i ×ˢ T.B i := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
  constructor
  · rintro rfl; exact cellOf_spec T p
  · intro h; exact (T.existsUnique p.1 p.2).unique (cellOf_spec T p) h

lemma measurable_cellOf : Measurable (cellOf T) :=
  measurable_to_countable' fun i => by
    rw [preimage_cellOf]; exact (T.measurableSet_A i).prod (T.measurableSet_B i)

lemma lintegral_cellOf (G : Fin T.m → ℝ≥0∞) :
    ∫⁻ p, G (cellOf T p) ∂gaussPair n = ∑ i, G i * gaussPair n (T.A i ×ˢ T.B i) := by
  rw [← lintegral_map (Measurable.of_discrete) (measurable_cellOf T), lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply (measurable_cellOf T) (measurableSet_singleton i), preimage_cellOf]

end Cells

instance instProbGaussPair36 (n : ℕ) : IsProbabilityMeasure (gaussPair n) := by
  unfold gaussPair; infer_instance

lemma log_one_div_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : 0 ≤ Real.log (1 / a) := by
  rw [one_div, Real.log_inv]; linarith [Real.log_nonpos h0 h1]

lemma toReal_le_one' {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Set α) : (μ S).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := S))

lemma surprise_nonneg {n d : ℕ} (T : RectPartition (Vec n) (Mat n) d) (p : Vec n × Mat n) :
    0 ≤ surprise n T p :=
  add_nonneg (log_one_div_nonneg ENNReal.toReal_nonneg (toReal_le_one' _ _))
    (log_one_div_nonneg ENNReal.toReal_nonneg (toReal_le_one' _ _))

theorem part_ii {Ci : ℝ} (hCi : 0 < Ci)
    (hi : ∀ n k : ℕ, 1 ≤ k →
      ∀ (A : Set (Vec n)) (B : Set (Mat n)), MeasurableSet A → MeasurableSet B →
        0 < gaussVec n A → 0 < goe n B →
          ‖(1 / ((gaussVec n A).toReal * (goe n B).toReal)) •
              ∫ p in A ×ˢ B, Fk k n p.1 p.2 ∂(gaussPair n)‖ ≤
            (Ci * (Real.log (1 / (gaussVec n A).toReal) + Real.log (1 / (goe n B).toReal) + k)) ^
              ((3 : ℝ) * k / 2))
    (n k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    partitionBound n k d ≤
      ENNReal.ofReal (((5 * Ci / 2) ^ ((3 : ℝ) / 2)) ^ k * ((d : ℝ) + k) ^ ((3 : ℝ) * k / 2)) := by
  unfold partitionBound
  refine iSup_le fun T => ?_
  set q : ℝ := (3 : ℝ) * k / 2 with hq
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : 1 ≤ q := by rw [hq]; linarith
  have hq0 : 0 < q := by linarith
  set s : Fin T.m → ℝ := fun i =>
    Real.log (1 / (gaussVec n (T.A i)).toReal) + Real.log (1 / (goe n (T.B i)).toReal) with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i =>
    add_nonneg (log_one_div_nonneg ENNReal.toReal_nonneg (toReal_le_one' _ _))
      (log_one_div_nonneg ENNReal.toReal_nonneg (toReal_le_one' _ _))
  set φ : Fin T.m → ℝ := fun i => (Ci * (s i + k)) ^ q with hφ
  have hφ0 : ∀ i, 0 ≤ φ i := fun i => Real.rpow_nonneg (by have := hs0 i; positivity) _
  have hprod : ∀ i, gaussPair n (T.A i ×ˢ T.B i) = gaussVec n (T.A i) * goe n (T.B i) := by
    intro i; unfold gaussPair; rw [Measure.prod_prod]
  have hcell : ∀ i, ‖cellIntegral k n T i‖ ≤ (gaussPair n (T.A i ×ˢ T.B i)).toReal * φ i := by
    intro i
    by_cases h0 : gaussVec n (T.A i) = 0 ∨ goe n (T.B i) = 0
    · have hz : gaussPair n (T.A i ×ˢ T.B i) = 0 := by
        rw [hprod]; rcases h0 with h | h <;> simp [h]
      have : cellIntegral k n T i = 0 := by
        unfold cellIntegral
        rw [Measure.restrict_eq_zero.mpr hz, integral_zero_measure]
      rw [this, norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (hφ0 i)
    · push Not at h0
      have hA : 0 < gaussVec n (T.A i) := pos_iff_ne_zero.2 h0.1
      have hB : 0 < goe n (T.B i) := pos_iff_ne_zero.2 h0.2
      have hb := hi n k hk (T.A i) (T.B i) (T.measurableSet_A i) (T.measurableSet_B i) hA hB
      obtain ⟨hgA0, -⟩ := toReal_pos_le_one (gaussVec n) (T.A i) hA
      obtain ⟨hgB0, -⟩ := toReal_pos_le_one (goe n) (T.B i) hB
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div,
        inv_mul_le_iff₀ (by positivity)] at hb
      rw [hprod, ENNReal.toReal_mul]
      exact hb
  -- sum over cells
  have hsum : ENNReal.ofReal (condAbsMean k n T) ≤
      ∑ i, ENNReal.ofReal (φ i) * gaussPair n (T.A i ×ˢ T.B i) := by
    unfold condAbsMean
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (ENNReal.ofReal_le_ofReal (hcell i)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
      mul_comm]
  rw [← lintegral_cellOf T (fun i => ENNReal.ofReal (φ i))] at hsum
  have hpt : ∀ p, ENNReal.ofReal (φ (cellOf T p)) =
      ENNReal.ofReal (Ci ^ q) * ENNReal.ofReal (surprise n T p + k) ^ q := by
    intro p
    have h0 := surprise_nonneg T p
    simp only [hφ]
    rw [Real.mul_rpow hCi.le (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
    rfl
  simp_rw [hpt] at hsum
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_eq_eLpNorm_rpow _ _ (fun p => by have := surprise_nonneg T p; positivity) q hq0]
    at hsum
  have h21 := (VSPSqrt.lemma_2_1 n d T).2 k q (Nat.cast_nonneg k) hq1
  refine hsum.trans ?_
  have hD : 0 ≤ (d : ℝ) * Real.log 2 + k + q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  calc ENNReal.ofReal (Ci ^ q) *
        eLpNorm (fun p => surprise n T p + k) (ENNReal.ofReal q) (gaussPair n) ^ q
      ≤ ENNReal.ofReal (Ci ^ q) * ENNReal.ofReal ((d : ℝ) * Real.log 2 + k + q) ^ q := by
        gcongr
    _ = ENNReal.ofReal (Ci ^ q * ((d : ℝ) * Real.log 2 + k + q) ^ q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hD hq0.le, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hlog : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hD' : (d : ℝ) * Real.log 2 + k + q ≤ 5 / 2 * ((d : ℝ) + k) := by
          rw [hq]
          have : (d : ℝ) * Real.log 2 ≤ d := by
            have := Nat.cast_nonneg (α := ℝ) d; nlinarith
          linarith
        calc Ci ^ q * ((d : ℝ) * Real.log 2 + k + q) ^ q
            ≤ Ci ^ q * (5 / 2 * ((d : ℝ) + k)) ^ q := by gcongr
          _ = (5 * Ci / 2) ^ q * ((d : ℝ) + k) ^ q := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc,
              ← Real.mul_rpow hCi.le (by norm_num)]
            ring_nf
          _ = ((5 * Ci / 2) ^ ((3 : ℝ) / 2)) ^ k * ((d : ℝ) + k) ^ q := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            rw [hq]; ring_nf

end Main

end VSPSqrt.Lemma36Aux

open VSPSqrt MeasureTheory ProbabilityTheory Complex in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k →
      (∀ (A : Set (Vec n)) (B : Set (Mat n)), MeasurableSet A → MeasurableSet B →
        0 < gaussVec n A → 0 < goe n B →
          ‖(1 / ((gaussVec n A).toReal * (goe n B).toReal)) •
              ∫ p in A ×ˢ B, Fk k n p.1 p.2 ∂(gaussPair n)‖ ≤
            (C * (Real.log (1 / (gaussVec n A).toReal) + Real.log (1 / (goe n B).toReal) + k)) ^
              ((3 : ℝ) * k / 2)) ∧
      ∀ d : ℕ, partitionBound n k d ≤
        ENNReal.ofReal (C ^ k * ((d : ℝ) + k) ^ ((3 : ℝ) * k / 2)) := by
  obtain ⟨C0, hC0pos, hC0⟩ := VSPSqrt.Lemma36Aux.decoupled_moment
  set Ci := 16 * (2 * Real.exp 2 * C0 ^ 2) with hCidef
  have hCi : 0 < Ci := by positivity
  have hi : ∀ n k : ℕ, 1 ≤ k →
      ∀ (A : Set (Vec n)) (B : Set (Mat n)), MeasurableSet A → MeasurableSet B →
        0 < gaussVec n A → 0 < goe n B →
          ‖(1 / ((gaussVec n A).toReal * (goe n B).toReal)) •
              ∫ p in A ×ˢ B, Fk k n p.1 p.2 ∂(gaussPair n)‖ ≤
            (Ci * (Real.log (1 / (gaussVec n A).toReal) + Real.log (1 / (goe n B).toReal) + k)) ^
              ((3 : ℝ) * k / 2) :=
    fun n k hk A B hA hB hApos hBpos =>
      VSPSqrt.Lemma36Aux.Main.part_i hC0 hC0pos n k hk A B hA hB hApos hBpos
  refine ⟨max Ci ((5 * Ci / 2) ^ ((3 : ℝ) / 2)), lt_max_of_lt_left hCi, fun n k hk => ⟨?_, ?_⟩⟩
  · intro A B hA hB hApos hBpos
    refine (hi n k hk A B hA hB hApos hBpos).trans ?_
    obtain ⟨hgA0, hgA1⟩ := VSPSqrt.Lemma36Aux.Main.toReal_pos_le_one (gaussVec n) A hApos
    obtain ⟨hgB0, hgB1⟩ := VSPSqrt.Lemma36Aux.Main.toReal_pos_le_one (goe n) B hBpos
    have ha := VSPSqrt.Lemma36Aux.Main.log_one_div_nonneg hgA0.le hgA1
    have hb := VSPSqrt.Lemma36Aux.Main.log_one_div_nonneg hgB0.le hgB1
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro d
    refine (VSPSqrt.Lemma36Aux.Main.part_ii hCi hi n k hk d).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ (5 * Ci / 2) ^ ((3 : ℝ) / 2) := by positivity
    have h2 : 0 ≤ ((d : ℝ) + k) ^ ((3 : ℝ) * k / 2) := by positivity
    gcongr
    exact le_max_right _ _
