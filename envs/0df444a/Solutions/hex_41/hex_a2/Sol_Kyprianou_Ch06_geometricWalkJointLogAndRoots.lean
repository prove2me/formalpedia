-- Prove2me | solution 1 for Kyprianou.Ch06.geometricWalkJointLogAndRoots
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:54:22.772946+00:00
-- url     : https://prove2.me/submissions/210f77f1-3b8a-42ea-9c3c-b1a6a878b489

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Theorems.hex_ed.hex_7a.Thm_Kyprianou_Ch06_finiteIntensityCompoundPoissonCharacterLaw
open MeasureTheory Filter Set Function
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- The weighted increment rectangle law determines the characteristic
function of the walk on every count atom. -/
private theorem localPrefix {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hzero : ∀ᵐ w ∂P, S 0 w = 0)
    (A : Set Omega) (hA : MeasurableSet A) (k : Nat)
    (h : ∀ B : Fin k → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ B i}) =
        P A * ∏ i : Fin k, P {w | S 1 w ∈ B i}) :
    ∀ theta : Real,
      (∫ w in A, Complex.exp (Complex.I * (↑(theta * S k w) : Complex)) ∂P) =
        ((P A).toReal : Complex) *
          (∫ w, Complex.exp (Complex.I * (↑(theta * S 1 w) : Complex)) ∂P)^k := by
  let V : Omega → Fin k → Real := fun w i => S (i.val+1) w - S i.val w
  have hV : Measurable V := measurable_pi_lambda _ fun i => (hS _).sub (hS _)
  let mu := P.map (S 1)
  let _ : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  have he : (P.restrict A).map V = P A • Measure.pi (fun _ : Fin k => mu) := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin k => {s : Set Real | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      have hm (i : Fin k) : MeasurableSet (B i) := hB i (mem_univ i)
      have hb : MeasurableSet (Set.pi univ B) := MeasurableSet.pi (to_countable univ) fun i _ => hm i
      rw [Measure.map_apply hV hb, Measure.restrict_apply (hV hb),
        Measure.smul_apply, Measure.pi_pi]
      simp only [smul_eq_mul,mu,Measure.map_apply (hS 1) (hm _)]
      simpa [V,Set.inter_comm,Set.preimage,Set.mem_univ_pi] using h B hm
    · rw [Measure.map_apply hV MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
        Measure.smul_apply,Measure.pi_univ]
      simp
  intro theta
  let f : Real → Complex := fun x => Complex.exp (Complex.I * (↑(theta*x) : Complex))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have ht (w : Omega) : (∑ i : Fin k, V w i) = S k w - S 0 w := by
    change (∑ i : Fin k, (fun n : Nat => S (n+1) w - S n w) i) = _
    rw [Fin.sum_univ_eq_sum_range (fun n : Nat => S (n+1) w - S n w) k]
    exact Finset.sum_range_sub (fun n => S n w) k
  have hprod (v : Fin k → Real) : f (∑ i, v i) = ∏ i, f (v i) := by
    dsimp [f]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum]
  have hfirst : (∫ w in A, f (S k w) ∂P) =
      ∫ w in A, (∏ i, f (V w i)) ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hzero] with w hw
    rw [← hprod, ht, hw, sub_zero]
  change (∫ w in A, f (S k w) ∂P) = _
  rw [hfirst]
  have hmeas : Measurable (fun v : Fin k → Real => ∏ i, f (v i)) := by fun_prop
  rw [← integral_map hV.aemeasurable hmeas.aestronglyMeasurable, he,
    integral_smul_measure,integral_fintype_prod_eq_pow]
  rw [Fintype.card_fin, integral_map (hS 1).aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The Mercator series evaluation used in Kyprianou Exercise 6.9(i). -/
private theorem localMercator (p : Real) (hp : 0 < p ∧ p < 1) (z : Complex) (hz : ‖z‖ ≤ 1) :
    let q : Real := 1-p
    Complex.exp (-(∑' n : Nat,
      ((q ^ (n+1) / (n+1 : Real) : Real) : Complex) * (1-z^(n+1)))) =
      (p : Complex)/(1-(q : Complex)*z) := by
  dsimp only
  let q : Real := 1-p
  have hq : 0 < q := sub_pos.mpr hp.2
  have hq' : q < 1 := sub_lt_self 1 hp.1
  have hqnorm : ‖(q : Complex)‖ < 1 := by simpa [Complex.norm_real,abs_of_pos hq] using hq'
  have hqz : ‖(q : Complex)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    nlinarith
  have h1 := Complex.hasSum_taylorSeries_neg_log' hqnorm
  have h2 := Complex.hasSum_taylorSeries_neg_log' hqz
  have hterm (n : Nat) :
      ((q ^ (n+1) / (n+1 : Real) : Real) : Complex) * (1-z^(n+1)) =
      (q : Complex)^(n+1)/(n+1 : Nat) -
        ((q : Complex)*z)^(n+1)/(n+1 : Nat) := by
    push_cast
    rw [mul_pow]
    ring
  change Complex.exp (-(∑' n : Nat,
      ((q ^ (n+1) / (n+1 : Real) : Real) : Complex) * (1-z^(n+1)))) = _
  simp_rw [hterm]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [(h1.sub h2).tsum_eq]
  have hA : 1 - (q : Complex) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  have hB : 1 - (q : Complex)*z ≠ 0 := by
    intro h
    have h' : (q : Complex)*z = 1 := by linear_combination -h
    rw [h',norm_one] at hqz
    exact (lt_irrefl _ hqz)
  rw [show -(-Complex.log (1-(q : Complex)) - -Complex.log (1-(q : Complex)*z)) =
    Complex.log (1-(q : Complex)) - Complex.log (1-(q : Complex)*z) by ring,
    Complex.exp_sub,Complex.exp_log hA,Complex.exp_log hB]
  congr 1
  dsimp [q]
  push_cast
  ring

/-- Logarithmically weighted probability laws yield all convolution roots. -/
private theorem localRoots {E : Type} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (mu : Nat → Measure E) (hm : ∀ n, IsProbabilityMeasure (mu n))
    (m : Nat) (hm0 : 0 < m) :
    ∃ nu : Measure E, IsProbabilityMeasure nu ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂nu)^m =
          Complex.exp (-(∑' n : Nat, ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
            (1-∫ x, f x ∂mu n))) := by
  let w (n : Nat) : Real := q^(n+1)/(n+1 : Real)
  have hw (n : Nat) : 0 ≤ w n := by dsimp [w]; positivity
  have hs : Summable w := by
    apply Summable.of_nonneg_of_le hw _ (summable_geometric_of_lt_one hq hq1)
    intro n
    dsimp [w]
    rw [pow_succ]
    apply (div_le_iff₀ (by positivity : 0 < (n : Real)+1)).mpr
    have hn : 0 ≤ q^n := pow_nonneg hq _
    nlinarith [mul_nonneg hn (Nat.cast_nonneg (α := Real) n)]
  let L := Measure.sum fun n => ENNReal.ofReal (w n) • mu n
  have hL : IsFiniteMeasure L := by
    constructor
    change (Measure.sum _) Set.univ < ⊤
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,smul_eq_mul]
    have he (n : Nat) : mu n Set.univ = 1 := (hm n).measure_univ
    simp_rw [he,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hs]
    exact ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure L := hL
  let K := ENNReal.ofReal (1/(m : Real)) • L
  let _ : IsFiniteMeasure K := ⟨by dsimp [K]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top L _)⟩
  obtain ⟨nu,hnu,hchar⟩ := Kyprianou.Ch06.finiteIntensityCompoundPoissonCharacterLaw K
  refine ⟨nu,hnu,?_⟩
  intro f hf hb h0 hadd
  rw [hchar f hf hb h0 hadd, ← Complex.exp_nat_mul]
  have hi : Integrable (fun x => f x-1) L :=
    (integrable_const (2 : Real)).mono' (hf.sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        calc ‖f x-1‖ ≤ ‖f x‖ + ‖(1 : Complex)‖ := norm_sub_le _ _
             _ ≤ 2 := by norm_num; linarith [hb x])
  have hsum : (∫ x, f x-1 ∂L) =
      ∑' n : Nat, (w n : Complex)*(∫ x, f x ∂mu n - 1) := by
    change (∫ x, f x-1 ∂Measure.sum _) = _
    rw [integral_sum_measure hi]
    apply tsum_congr
    intro n
    let _ : IsProbabilityMeasure (mu n) := hm n
    have hif : Integrable f (mu n) := (integrable_const (1 : Real)).mono'
      hf.aestronglyMeasurable (Eventually.of_forall hb)
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hw n),integral_sub hif (integrable_const _)]
    simp [Complex.real_smul]
  congr 1
  change (m : Complex) * (∫ x, f x-1 ∂K) = _
  rw [show (∫ x, f x-1 ∂K) = (1/(m : Real)) • (∫ x, f x-1 ∂L) by
    dsimp [K]; simp only [integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(m : Real)),Complex.real_smul]]
  simp only [Complex.real_smul]
  have hmne : (m : Complex) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm0)
  push_cast
  rw [show (m : Complex) * (1/(m : Complex) * (∫ x, f x-1 ∂L)) =
    (∫ x, f x-1 ∂L) by field_simp]
  rw [hsum, ← tsum_neg]
  apply tsum_congr
  intro n
  dsimp [w]
  push_cast
  ring
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega,
        (↑(s ^ Gamma omega) : Complex) *
          Complex.exp (Complex.I *
            (↑(theta * S (Gamma omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (1 - (↑(s ^ (n + 1)) : Complex) *
              (∫ omega,
                Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
                ∂P))))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real),
        IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega,
            (↑(s ^ Gamma omega) : Complex) *
              Complex.exp (Complex.I *
                (↑(theta * S (Gamma omega) omega) : Complex)) ∂P) =
          (∫ z : Nat × Real,
            (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I *
                (↑(theta * z.2) : Complex)) ∂nu) ^ m) := by
  dsimp only
  let q : Real := 1-p
  have hq : 0 ≤ q := sub_nonneg.mpr hp.2.le
  have hq1 : q < 1 := sub_lt_self 1 hp.1
  let phi (theta : Real) := ∫ w, Complex.exp (Complex.I * (↑(theta * S 1 w) : Complex)) ∂P
  have hnorm (theta : Real) (x : Real) : ‖Complex.exp (Complex.I * (↑(theta*x) : Complex))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re]
  have hb (theta : Real) : ‖phi theta‖ ≤ 1 := by
    calc
      _ ≤ ∫ w, ‖Complex.exp (Complex.I * (↑(theta*S 1 w) : Complex))‖ ∂P := norm_integral_le_integral_norm _
      _ = 1 := by simp_rw [hnorm]; simp
  have hfixed (k : Nat) (theta : Real) :
      (∫ w, Complex.exp (Complex.I * (↑(theta*S k w) : Complex)) ∂P) = phi theta ^ k := by
    have h := localPrefix P S hSMeas hZero Set.univ MeasurableSet.univ k
      (fun B hB => by simpa using hIncrements k B hB) theta
    simpa [phi] using h
  have hstop (s theta : Real) (hs : 0 < s) (hs1 : s ≤ 1) :
      (∫ w, (↑(s^Gamma w) : Complex)*Complex.exp (Complex.I*(↑(theta*S (Gamma w) w) : Complex)) ∂P) =
        (p : Complex)/(1-(q : Complex)*(s : Complex)*phi theta) := by
    let A (n : Nat) := {w | Gamma w = n}
    have hA (n : Nat) : MeasurableSet (A n) := hGammaMeas (measurableSet_singleton n)
    have hd : Pairwise (Disjoint on A) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun w hi hj => hij ((show Gamma w = i from hi).symm.trans (show Gamma w = j from hj))
    have hu : (⋃ n, A n) = Set.univ := by
      ext w; simp only [Set.mem_iUnion,Set.mem_univ,iff_true]; exact ⟨Gamma w,rfl⟩
    let f (w : Omega) := (↑(s^Gamma w) : Complex)*Complex.exp (Complex.I*(↑(theta*S (Gamma w) w) : Complex))
    have hSm : Measurable (fun w => S (Gamma w) w) :=
      (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hSMeas).comp (hGammaMeas.prodMk measurable_id)
    have hf : Measurable f := ((measurable_of_countable (fun n : Nat => (↑(s^n) : Complex))).comp hGammaMeas).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hSm))))
    have hfi : Integrable f P := (integrable_const (1 : Real)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun w => by
      dsimp [f]; rw [norm_mul,hnorm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs.le _)]; exact pow_le_one₀ hs.le hs1)
    have hsplit := integral_iUnion hA hd (hfi.integrableOn (s := ⋃ n, A n))
    rw [hu,Measure.restrict_univ] at hsplit
    change (∫ w, f w ∂P) = _
    rw [hsplit]
    have ht (n : Nat) : (∫ w in A n, f w ∂P) = (p : Complex)*((q : Complex)*(s : Complex)*phi theta)^n := by
      have he : (∫ w in A n, f w ∂P) = ∫ w in A n, (↑(s^n) : Complex)*Complex.exp (Complex.I*(↑(theta*S n w) : Complex)) ∂P :=
        setIntegral_congr_fun (hA n) (fun w hw => by have hh : Gamma w = n := hw; simp [f,hh])
      rw [he,integral_const_mul]
      have h := localPrefix P S hSMeas hZero (A n) (hA n) n
        (fun B hB => by
          have hh := hGeoIndependent n n B hB
          rw [hIncrements n B hB] at hh
          exact hh) theta
      rw [h,hGeo n,ENNReal.toReal_ofReal (mul_nonneg hp.1.le (pow_nonneg hq n))]
      simp only [phi,q,Complex.ofReal_mul,Complex.ofReal_pow]
      rw [mul_pow,mul_pow]
      ring
    simp_rw [ht]
    have hlt : ‖(q : Complex)*(s : Complex)*phi theta‖ < 1 := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq,abs_of_nonneg hs.le]
      have h1 : q*s ≤ q := by nlinarith
      exact lt_of_le_of_lt (by nlinarith [norm_nonneg (phi theta),hb theta]) hq1
    rw [tsum_mul_left,(hasSum_geometric_of_norm_lt_one hlt).tsum_eq,div_eq_mul_inv]
  have hlog (s theta : Real) (hs : 0 < s) (hs1 : s ≤ 1) :
      (∫ w, (↑(s^Gamma w) : Complex)*Complex.exp (Complex.I*(↑(theta*S (Gamma w) w) : Complex)) ∂P) =
        Complex.exp (-(∑' n : Nat, ((↑(q^(n+1)/(n+1 : Real)) : Complex)*
          (1-(↑(s^(n+1)) : Complex)*(∫ w, Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex)) ∂P))))) := by
    rw [hstop s theta hs hs1]
    have hz : ‖(s : Complex)*phi theta‖ ≤ 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.le]
      nlinarith [norm_nonneg (phi theta),hb theta]
    have h := localMercator p hp ((s : Complex)*phi theta) hz
    dsimp only at h
    simp_rw [hfixed,Complex.ofReal_pow,← mul_pow]
    rw [h, mul_assoc]
  refine ⟨hlog,?_⟩
  intro m hm
  let mu (n : Nat) := P.map (fun w => (n+1,S (n+1) w))
  have hM (n : Nat) : Measurable (fun w => (n+1,S (n+1) w)) := measurable_const.prodMk (hSMeas _)
  obtain ⟨nu,hnu,hroot⟩ := localRoots q hq hq1 mu (fun n => Measure.isProbabilityMeasure_map (hM n).aemeasurable) m hm
  refine ⟨nu,hnu,?_⟩
  intro s theta hs hs1
  let f (z : Nat × Real) := (↑(s^z.1) : Complex)*Complex.exp (Complex.I*(↑(theta*z.2) : Complex))
  have hf : Measurable f := ((measurable_of_countable (fun n : Nat => (↑(s^n) : Complex))).comp measurable_fst).mul (by fun_prop)
  have hfb (z : Nat × Real) : ‖f z‖ ≤ 1 := by
    dsimp [f]; rw [norm_mul,hnorm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs.le _)]; exact pow_le_one₀ hs.le hs1
  have hf0 : f 0 = 1 := by simp [f]
  have hfm (x y : Nat × Real) : f (x+y) = f x*f y := by
    dsimp [f]; rw [pow_add,Complex.ofReal_mul,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]; ring
  rw [hlog s theta hs hs1, hroot f hf hfb hf0 hfm]
  congr 2
  apply tsum_congr
  intro n
  have he : (∫ z, f z ∂mu n) = (↑(s^(n+1)) : Complex)*(∫ w, Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex)) ∂P) := by
    dsimp [mu]
    rw [integral_map (hM n).aemeasurable hf.aestronglyMeasurable]
    change (∫ w, (↑(s^(n+1)) : Complex)*Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex)) ∂P) = _
    exact integral_const_mul _ _
  rw [he]
