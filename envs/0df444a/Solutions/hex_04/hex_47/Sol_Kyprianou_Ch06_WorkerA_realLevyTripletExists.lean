-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.realLevyTripletExists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:42:38.725607+00:00
-- url     : https://prove2.me/submissions/33d04232-534c-47f4-a640-f0caa2263501

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_19.hex_8d.Thm_levy_foundations_charFun_eq_exp_mul
import Theorems.hex_12.hex_03.Thm_levy_foundations_charFun_continuous_log
import Theorems.hex_58.hex_f4.Thm_levy_foundations_semigroup_exponent_is_levyKhintchine
import Theorems.hex_47.hex_3d.Thm_levy_foundations_compensatedIntegrable
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory ProbabilityTheory Filter Topology Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A continuous real function with integer values and zero at zero vanishes. -/
theorem integer_continuous_zero (f : Real → Real) (hf : Continuous f) (h0 : f 0 = 0)
    (hi : ∀ x, ∃ k : Int, f x = k) : ∀ x, f x = 0 := by
  intro x
  by_contra hn
  obtain ⟨k,hk⟩ := hi x
  rcases lt_or_gt_of_ne hn with h | h
  · have hk' : k ≤ -1 := by
      have : k < 0 := by exact_mod_cast (hk ▸ h)
      omega
    have hl : f x ≤ -1 := by rw [hk]; exact_mod_cast hk'
    obtain ⟨y,hy⟩ := intermediate_value_univ x 0 hf
      (show (-1/2 : Real) ∈ Icc (f x) (f 0) from ⟨by linarith,by rw [h0]; norm_num⟩)
    obtain ⟨j,hj⟩ := hi y
    have hj' : (j : Real) = -1/2 := hj.symm.trans hy
    have h1 : -1 < j := by exact_mod_cast (show (-1 : Real) < j by linarith)
    have h2 : j < 0 := by exact_mod_cast (show (j : Real) < 0 by linarith)
    omega
  · have hk' : 1 ≤ k := by
      have : 0 < k := by exact_mod_cast (hk ▸ h)
      omega
    have hl : 1 ≤ f x := by rw [hk]; exact_mod_cast hk'
    obtain ⟨y,hy⟩ := intermediate_value_univ 0 x hf
      (show (1/2 : Real) ∈ Icc (f 0) (f x) from ⟨by rw [h0]; norm_num,by linarith⟩)
    obtain ⟨j,hj⟩ := hi y
    have hj' : (j : Real) = 1/2 := hj.symm.trans hy
    have h1 : 0 < j := by exact_mod_cast (show (0 : Real) < j by linarith)
    have h2 : j < 1 := by exact_mod_cast (show (j : Real) < 1 by linarith)
    omega

/-- The continuous logarithm of a nonvanishing characteristic function is unique at zero. -/
theorem normalised_log_unique (f g : Real → Complex)
    (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (he : ∀ x, Complex.exp (f x) = Complex.exp (g x)) : ∀ x, f x = g x := by
  let v : Real → Real := fun x => (f x - g x).im / (2*Real.pi)
  have hv : Continuous v := (Complex.continuous_im.comp (hf.sub hg)).div_const _
  have hv0 : v 0 = 0 := by simp [v,hf0,hg0]
  have hvint (x : Real) : ∃ k : Int, v x = k := by
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he x)
    refine ⟨k,?_⟩
    dsimp [v]
    rw [hk]
    simp [Complex.mul_im,Complex.mul_re,Complex.add_im]

  have hz := integer_continuous_zero v hv hv0 hvint
  intro x
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he x)
  have hki : (k : Real) = 0 := by
    have hh := hz x
    dsimp [v] at hh
    rw [hk] at hh
    simp [Complex.mul_im,Complex.mul_re,Complex.add_im] at hh
    exact_mod_cast hh
  have hk0 : k = 0 := by exact_mod_cast hki
  simpa [hk0] using hk

/-- Two complex numbers with equal exponentials after every positive integer rescaling agree. -/
theorem exp_rescale_unique (a b : Complex)
    (h : ∀ n : Nat, 0 < n → Complex.exp ((n : Complex)⁻¹*a) =
      Complex.exp ((n : Complex)⁻¹*b)) : a = b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((|a.im|+|b.im|+1)/Real.pi)
  have hnpos : 0 < n := by
    have hh : 0 < (|a.im|+|b.im|+1)/Real.pi := by positivity
    exact_mod_cast hh.trans hn
  have hnR : 0 < (n : Real) := by exact_mod_cast hnpos
  have hna : |a.im| < (n : Real)*Real.pi := by
    have hh := (div_lt_iff₀ Real.pi_pos).mp hn
    linarith [abs_nonneg b.im]
  have hnb : |b.im| < (n : Real)*Real.pi := by
    have hh := (div_lt_iff₀ Real.pi_pos).mp hn
    linarith [abs_nonneg a.im]
  have him (z : Complex) : ((n : Complex)⁻¹*z).im = z.im/(n : Real) := by
    change (((n : Real) : Complex)⁻¹ * z).im = z.im/(n : Real)
    rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [div_eq_mul_inv,mul_comm]
  have hbnd (z : Complex) (hz : |z.im| < (n : Real)*Real.pi) :
      -Real.pi < ((n : Complex)⁻¹*z).im ∧ ((n : Complex)⁻¹*z).im ≤ Real.pi := by
    rw [him]
    obtain ⟨hl,hu⟩ := abs_lt.mp hz
    exact ⟨(lt_div_iff₀ hnR).mpr (by linarith),
      (div_le_iff₀ hnR).mpr (by linarith)⟩
  have ha := hbnd a hna
  have hb := hbnd b hnb
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi ha.1 ha.2 hb.1 hb.2 (h n hnpos)
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast (ne_of_gt hnpos))) he

/-- The pointwise semigroup exponent is the continuous normalised logarithm at time one. -/
theorem fnd_exponent_continuous {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (Y : NNReal → Omega → Real)
    (hY : LevyFoundations.IsLevyProcess Y P) (hm : ∀ t, Measurable (Y t)) :
    Continuous (LevyFoundations.charExponent hY) := by
  let φ := LevyFoundations.charExponent hY
  have hexp (t : NNReal) (x : Real) :
      charFun (P.map (Y t)) x = Complex.exp (((t : Real) : Complex)*φ x) :=
    levy_foundations_charFun_eq_exp_mul hY hm t x
  letI : IsProbabilityMeasure (P.map (Y 1)) := Measure.isProbabilityMeasure_map (hm 1).aemeasurable
  obtain ⟨ψ,hψ,hψ0,hψe⟩ := levy_foundations_charFun_continuous_log
    (μ := P.map (Y 1)) (fun x => (hexp 1 x) ▸ Complex.exp_ne_zero _)
  have heq (x : Real) : φ x = ψ x := by
    apply exp_rescale_unique
    intro n hn
    let r : NNReal := (n : NNReal)⁻¹
    have hrC : ((r : Real) : Complex) = (n : Complex)⁻¹ := by
      simp [r, NNReal.coe_inv, Complex.ofReal_inv]
    letI : IsProbabilityMeasure (P.map (Y r)) := Measure.isProbabilityMeasure_map (hm r).aemeasurable
    obtain ⟨g,hg,hg0,hge⟩ := levy_foundations_charFun_continuous_log
      (μ := P.map (Y r)) (fun x => (hexp r x) ▸ Complex.exp_ne_zero _)
    have hnC : (n : Complex) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    have hgψ : ∀ u, (n : Complex)*g u = ψ u := by
      apply normalised_log_unique
      · exact continuous_const.mul hg
      · exact hψ
      · simp [hg0]
      · exact hψ0
      · intro u
        rw [Complex.exp_nat_mul,← hge,hexp r u,← Complex.exp_nat_mul,hrC,
          ← mul_assoc,mul_inv_cancel₀ hnC,one_mul,← hψe,hexp 1 u]
        simp
    have hgx : g x = (n : Complex)⁻¹ * ψ x := by
      rw [← hgψ x,← mul_assoc,inv_mul_cancel₀ hnC,one_mul]
    rw [← hgx,← hge,hexp r x,hrC]
  have hfun : φ = ψ := funext heq
  change Continuous φ
  rw [hfun]
  exact hψ

/-- Recover the full source triplet from the continuous characteristic semigroup. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    ∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
      IsLevyKhintchineTriplet P X b sigma2 nu := by
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have hF : LevyFoundations.IsLevyProcess Y P :=
    ⟨hY.start_zero,hY.indep_increments,hY.stationary_increments,hY.cadlag_ae⟩
  have hm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0 <;> simp [Y,ht,hX.1 t]
  let φ := LevyFoundations.charExponent hF
  have hexp (t : NNReal) (x : Real) :
      charFun (P.map (Y t)) x = Complex.exp (((t : Real) : Complex)*φ x) :=
    levy_foundations_charFun_eq_exp_mul hF hm t x
  obtain ⟨T,hT⟩ := levy_foundations_semigroup_exponent_is_levyKhintchine φ
    (fnd_exponent_continuous P Y hF hm) (by
      intro t ht
      refine ⟨P.map (Y t.toNNReal), Measure.isProbabilityMeasure_map (hm _).aemeasurable,?_⟩
      intro x
      simpa [Real.toNNReal_of_nonneg ht] using hexp t.toNNReal x)
  have hcond := T.levyMeasure_condition
  refine ⟨T.drift,T.gaussianVariance,T.levyMeasure,hcond.1,hcond.2,?_,?_⟩
  · intro x
    convert levy_foundations_compensatedIntegrable T.levyMeasure hcond x using 1
    funext z
    unfold LevyFoundations.compensatedIntegrand
    push_cast
    split_ifs <;> ring
  · intro t x
    have hnorm : Y t =ᵐ[P] X t := by
      by_cases ht : t = 0
      · subst t
        filter_upwards [hX.2.1] with w hw
        simp [Y,hw]
      · exact Filter.Eventually.of_forall (fun w => by simp [Y,ht])
    have h := hexp t x
    rw [Measure.map_congr hnorm,hT x,charFun_apply_real,
      integral_map (hX.1 t).aemeasurable (by fun_prop)] at h
    have h1 : (fun w => Complex.exp ((x : Complex)*(X t w : Complex)*Complex.I)) =
        fun w => Complex.exp (Complex.I * (↑(x * X t w) : Complex)) := by
      funext w
      push_cast
      congr 1
      ring
    rw [h1] at h
    unfold LevyFoundations.exponent at h
    have h2 : (fun z => LevyFoundations.compensatedIntegrand x z) =
        fun z => Complex.exp (Complex.I * (↑(x*z) : Complex)) - 1 -
          (if |z| < 1 then Complex.I * (↑(x*z) : Complex) else 0) := by
      funext z
      unfold LevyFoundations.compensatedIntegrand
      push_cast
      split_ifs <;> ring
    rw [h2] at h
    convert h using 2 <;> push_cast <;> ring
