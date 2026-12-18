-- Prove2me | solution 1 for AnonPricingLarge.single_unit_revenue_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:08:03.954091+00:00
-- url     : https://prove2.me/submissions/829c51a3-8c11-4e0f-badb-ad697e887f2e

import Theorems.hex_72.hex_1c.Thm_AnonPricingLarge_single_unit_series
import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
open AnonPricingLarge
open MeasureTheory Filter Topology Set
namespace Enclosure

private def addPoly : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: addPoly as bs

private def timesPoly (p : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => addPoly (p.map (a*·)) (0 :: timesPoly p as)

private def scale : ℕ := 1397754985246196179643516245554686807198985085954560000
private def base : List ℕ := 0 :: (List.range 64).map (fun i => scale/(i+1)^2)
private def expStep (j : ℕ) (s : List ℕ × ℕ) : List ℕ × ℕ :=
  let d := j*scale*s.2
  (addPoly [d] (timesPoly base s.1),d)
private def calcExp : List ℕ × ℕ := ((List.range 11).map (·+1)).foldr expStep ([1],1)

private def roundSum (d : ℕ) (s : List ℕ) (idx : ℕ) : ℕ :=
  match s with
  | [] => 0
  | c::cs => 10^12*c/(d*idx*(idx+1)) + roundSum d cs (idx+1)

private def certificate (s : List ℕ × ℕ) : Bool :=
  match s.1 with
  | c::b::tail => s.2 > 0 && c == s.2 && b == s.2 && tail.length == 703 && roundSum s.2 tail 1 == 523797033432
  | _ => false

private def poly (u : ℝ) : List ℕ → ℝ
  | [] => 0
  | a::s => a+u*poly u s

private lemma poly_add (u : ℝ) (a b : List ℕ) : poly u (addPoly a b) = poly u a + poly u b := by
  induction a generalizing b with
  | nil => simp [poly,addPoly]
  | cons x xs ih => cases b <;> simp [poly,addPoly,ih] <;> ring

private lemma poly_map (u : ℝ) (d : ℕ) (s : List ℕ) : poly u (s.map (d*·)) = d*poly u s := by
  induction s with
  | nil => simp [poly]
  | cons a s ih => simp [poly,ih]; ring

private lemma poly_mul (u : ℝ) (a b : List ℕ) : poly u (timesPoly a b) = poly u a * poly u b := by
  induction b with
  | nil => simp [timesPoly,poly]
  | cons c b ih => rw [timesPoly,poly_add,poly_map,poly,poly,ih]; ring

private lemma scale_val (j : ℕ) (hj : j < 64) : scale/(j+1)^2 * (j+1)^2 = scale := by
  have h : ∀ i : Fin 64, scale/(i.val+1)^2 * (i.val+1)^2 = scale := by decide +kernel
  exact h ⟨j,hj⟩

private lemma poly_range (u : ℝ) (f : ℕ → ℕ) (n : ℕ) :
    poly u ((List.range n).map f) = ∑ j ∈ Finset.range n, (f j : ℝ)*u^j := by
  have app (s t : List ℕ) : poly u (s++t) = poly u s + u^s.length*poly u t := by
    induction s with
    | nil => simp [poly]
    | cons a s ih => simp [poly,ih,pow_succ]; ring
  induction n with
  | zero => simp [poly]
  | succ n ih => simp [List.range_succ,List.map_append,app,ih,Finset.sum_range_succ,poly]; ring

noncomputable def B (n : ℕ) (u : ℝ) := ∑ j ∈ Finset.range n, u^(j+1)/((j:ℝ)+1)^2
noncomputable def E (u : ℝ) := ∑ j ∈ Finset.range 12, (B 64 u)^j / j.factorial

private lemma base_val (u : ℝ) : poly u base = (scale:ℝ)*B 64 u := by
  rw [base,poly,poly_range,B,Finset.mul_sum,Finset.mul_sum]
  simp only [Nat.cast_zero,zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hh : ((scale/(j+1)^2 : ℕ) : ℝ)*((j:ℝ)+1)^2 = scale := by exact_mod_cast scale_val j (Finset.mem_range.mp hj)
  field_simp
  linear_combination (norm:=ring_nf) u^(j+1)*hh

private lemma step_val (u : ℝ) (j : ℕ) (hj : 0 < j) (s : List ℕ × ℕ) (hs : 0 < s.2) :
    0 < (expStep j s).2 ∧ poly u (expStep j s).1/(expStep j s).2 =
      1 + B 64 u/j*(poly u s.1/s.2) := by
  have hK : 0 < scale := by decide
  constructor
  · dsimp [expStep]; positivity
  · simp only [expStep,poly_add,poly,poly_mul,base_val,Nat.cast_mul]
    field_simp; ring

private lemma fold_value (u : ℝ) (l : List ℕ) (hl : ∀ j ∈ l, 0 < j) :
    0 < (l.foldr expStep ([1],1)).2 ∧ poly u (l.foldr expStep ([1],1)).1/(l.foldr expStep ([1],1)).2 = l.foldr (fun (j : ℕ) (z : ℝ) => 1+B 64 u/j*z) 1 := by
  induction l with
  | nil => simp [poly]
  | cons j l ih =>
    obtain ⟨hp,he⟩ := ih (fun i hi => hl _ (List.mem_cons_of_mem _ hi))
    obtain ⟨hs,hh⟩ := step_val u j (hl _ (by simp)) _ hp
    exact ⟨hs,hh.trans (by rw [he]; rfl)⟩

private lemma exp_val (u : ℝ) : poly u calcExp.1/calcExp.2 = E u := by
  have hall : ∀ j ∈ (List.range 11).map (·+1), 0 < j := by
    intro j hj; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj; omega
  unfold calcExp
  rw [(fold_value u _ hall).2]
  dsimp [E]
  norm_num [List.range_succ,Finset.sum_range_succ,Nat.factorial_succ]
  ring


private lemma pow_integral (j : ℕ) (hj : 0 < j) :
    IntegrableOn (fun x : ℝ => (1/x)^(j+1)) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, (1/x)^(j+1)) = 1/j := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h : (fun x : ℝ => (1/x)^(j+1)) = fun x : ℝ => x^(-((j:ℝ)+1)) := by
    funext x
    rw [← Nat.cast_add_one,Real.rpow_neg_eq_inv_rpow,Real.rpow_natCast,one_div]
  rw [h]; constructor
  · exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  · rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]; simp

private noncomputable def kernel (j : ℕ) (x : ℝ) := (1-1/x)*(1/x)^(j+1)

private lemma kernel_integral (j : ℕ) (hj : 0 < j) :
    IntegrableOn (kernel j) (Ioi 1) ∧
    (∫ x in Ioi 1, kernel j x) = 1/((j:ℝ)*(j+1)) := by
  have hf : kernel j = fun x => (1/x)^(j+1) - (1/x)^(j+1+1) := by funext x; simp [kernel,pow_succ]; ring
  rw [hf]
  obtain ⟨h1,i1⟩ := pow_integral j hj
  obtain ⟨h2,i2⟩ := pow_integral (j+1) (by omega)
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub h1 h2,i1,i2]
  push_cast; have hj' : (0:ℝ) < j := by exact_mod_cast hj
  field_simp; ring

private noncomputable def exactSum (d : ℕ) (s : List ℕ) (j : ℕ) : ℝ :=
  match s with
  | [] => 0
  | c::cs => (c:ℝ)/d/(j*(j+1:ℝ)) + exactSum d cs (j+1)

private lemma round_bounds (d : ℕ) (hd : 0 < d) (s : List ℕ) (j : ℕ) (hj : 0 < j) :
    (roundSum d s j : ℝ) ≤ 10^12*exactSum d s j ∧
    10^12*exactSum d s j ≤ (roundSum d s j : ℝ) + s.length := by
  induction s generalizing j with
  | nil => simp [roundSum,exactSum]
  | cons c s ih =>
    let v := d*j*(j+1)
    have hv : 0 < v := by dsimp [v]; positivity
    let w := 10^12*c/v
    have hwl : (w:ℝ)*v ≤ 10^12*c := by exact_mod_cast Nat.div_mul_le_self (10^12*c) v
    have hwu : (10:ℝ)^12*c ≤ (w+1:ℝ)*v := by exact_mod_cast (Nat.lt_mul_div_succ (10^12*c) hv).le.trans_eq (Nat.mul_comm _ _)
    have hv' : (0:ℝ) < v := by exact_mod_cast hv
    have he : (10:ℝ)^12*((c:ℝ)/d/(j*(j+1:ℝ))) = 10^12*c/v := by dsimp [v]; push_cast; simp [div_eq_mul_inv,mul_inv_rev]; ring
    have hl := (le_div_iff₀ hv').2 hwl
    have hu := (div_le_iff₀ hv').2 hwu
    obtain ⟨hl',hu'⟩ := ih (j+1) (by omega)
    change (↑(w + roundSum d s (j+1)) : ℝ) ≤ _ ∧ _ ≤ (↑(w + roundSum d s (j+1)) : ℝ) + (↑(s.length+1) : ℝ)
    rw [exactSum,mul_add,he]
    simp only [Nat.cast_add,Nat.cast_one]
    exact ⟨add_le_add hl hl',by linarith only [hu,hu']⟩

private lemma poly_integral (d : ℕ) (s : List ℕ) (j : ℕ) (hj : 0 < j) :
    IntegrableOn (fun x => kernel j x*poly (1/x) s/d) (Ioi 1) ∧
    (∫ x in Ioi 1, kernel j x*poly (1/x) s/d) = exactSum d s j := by
  induction s generalizing j with
  | nil => simp [poly,exactSum]
  | cons c s ih =>
    obtain ⟨hi,he⟩ := ih (j+1) (by omega)
    obtain ⟨hk,hek⟩ := kernel_integral j hj
    have funE : (fun x => kernel j x*poly (1/x) (c::s)/d) =
        fun x => (c/d:ℝ)*kernel j x + kernel (j+1) x*poly (1/x) s/d := by
      funext x; dsimp [poly,kernel]; ring
    rw [funE]
    exact ⟨(hk.const_mul _).add hi,by rw [integral_add (hk.const_mul _) hi,integral_const_mul,hek,he,exactSum]; ring⟩

private lemma approx_integral (hcheck : certificate calcExp = true) :
    let f := fun x : ℝ => 1-(1-1/x)*E (1/x)
    IntegrableOn f (Ioi 1) ∧ 0.47620296 ≤ (∫ x in Ioi 1, f x) ∧
    (∫ x in Ioi 1, f x) ≤ 0.47620297 := by
  dsimp only
  obtain ⟨cs,d,he⟩ : ∃ cs d, calcExp = (cs,d) := ⟨_,_,rfl⟩
  cases cs with
  | nil => simp [he,certificate] at hcheck
  | cons c cs =>
    cases cs with
    | nil => simp [he,certificate] at hcheck
    | cons b s =>
      simp [he,certificate,Bool.and_eq_true] at hcheck
      obtain ⟨⟨⟨⟨hd,hc⟩,hb⟩,hs⟩,hr⟩ := hcheck
      subst c; subst b
      have hh (u : ℝ) := exp_val u
      simp only [he,poly] at hh
      have hd' : (0:ℝ) < d := by exact_mod_cast hd
      have hf : (fun x : ℝ => 1-(1-1/x)*E (1/x)) = fun x =>
          (1/x)^(1+1:ℕ) - kernel 1 x*poly (1/x) s/d := by
        funext x; rw [← hh]; unfold kernel; field_simp; ring
      rw [hf]
      obtain ⟨hp,hep⟩ := pow_integral 1 (by decide)
      obtain ⟨hi,hei⟩ := poly_integral d s 1 (by decide)
      refine ⟨hp.sub hi,?_⟩
      rw [integral_sub hp hi,hep,hei]
      obtain ⟨hl,hu⟩ := round_bounds d hd s 1 (by decide)
      rw [hr] at hl hu
      rw [hs] at hu
      norm_num at hl hu ⊢
      constructor <;> linarith
private lemma partial_error {u L : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hL : HasSum (fun j : ℕ => u^(j+1)/((j:ℝ)+1)^2) L) (n : ℕ) (hn : 0 < n) :
    B n u ≤ L ∧ L ≤ B n u + u^(n+1)/n := by
  refine ⟨by rw [← hL.tsum_eq]; exact hL.summable.sum_le_tsum _ (fun j _ => by positivity),?_⟩
  have hh (m : ℕ) : B (n+m) u ≤ B n u + u^(n+1)*(1/(n:ℝ)-1/(n+m:ℕ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hpn : (0:ℝ) < (n+m:ℕ) := by exact_mod_cast (show 0 < n+m by omega)
      have hpow : u^(n+m+1) ≤ u^(n+1) := pow_le_pow_of_le_one hu hu1 (by omega)
      have h1 : u^(n+m+1)/(((n+m:ℕ):ℝ)+1)^2 ≤ u^(n+1)/(((n+m:ℕ):ℝ)*((n+m:ℕ)+1)) := by
        apply div_le_div₀ (by positivity) hpow (by positivity)
        nlinarith
      have he : u^(n+1)/(((n+m:ℕ):ℝ)*((n+m:ℕ)+1)) =
          u^(n+1)*(1/(n+m:ℕ) - 1/(((n+m:ℕ):ℝ)+1)) := by field_simp; ring
      rw [he] at h1
      change B ((n+m)+1) u ≤ _
      rw [show B ((n+m)+1) u = B (n+m) u + u^(n+m+1)/(((n+m:ℕ):ℝ)+1)^2 from Finset.sum_range_succ ..]
      push_cast at ih h1 ⊢
      rw [← add_assoc (n:ℝ) (m:ℝ) 1]; linarith
  apply le_of_tendsto hL.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop n] with j hj
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  apply (hh m).trans
  have hx : 0 ≤ u^(n+1)*(1/((n+m:ℕ):ℝ)) := by positivity
  simp only [div_eq_mul_inv] at hx ⊢; linarith

private lemma shape (x : ℝ) (hx : 1 < x) :
    let u := 1/x
    let f := 1-Real.exp (-QStar 1 x)
    let approx := 1-(1-u)*E u
    f ≤ approx ∧ approx - f ≤ (1-u)*(8/64*u^65 + (2^13:ℝ)/(Nat.factorial 12)*u^12) := by
  dsimp only
  let u := 1/x
  have hx0 : 0 < x := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : u < 1 := (div_lt_one hx0).2 hx
  let L := -Real.log (1-u)-QStar 1 x
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x:=u) (by simpa [abs_of_pos hu] using hu1)
  have hQ := (single_unit_series x hx).2.2.2
  have hL : HasSum (fun j : ℕ => u^(j+1)/((j:ℝ)+1)^2) L := by
    apply (hlog.sub hQ).congr_fun
    intro j
    simp only [Pi.sub_apply,zpow_neg,zpow_add₀ hx0.ne',zpow_natCast,zpow_one]
    dsimp [u]; rw [one_div_pow,pow_succ]; field_simp; ring
  obtain ⟨hlo,hhi⟩ := partial_error hu.le hu1.le hL 64 (by decide)
  have h2 := (partial_error hu.le hu1.le hL 1 (by decide)).2
  have hL2 : L ≤ 2*u := by simp [B] at h2; nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu1.le)]
  have hb : 0 ≤ B 64 u := Finset.sum_nonneg (fun _ _ => by positivity)
  have hE := Real.sum_le_exp_of_nonneg hb 12
  have hbound : Real.exp L ≤ 8 := by
    calc
      _ ≤ Real.exp (1+1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add _ _
      _ ≤ _ := by nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1,
        mul_nonneg (sub_nonneg.mpr Real.exp_one_lt_d9.le) (add_nonneg (Real.exp_pos 1).le (by norm_num : (0:ℝ) ≤ 2.7182818286))]
  have hdiff : Real.exp L-Real.exp (B 64 u) ≤ 8/64*u^65 := by
    have he := Real.add_one_le_exp (B 64 u - L)
    have h := mul_le_mul_of_nonneg_left he (Real.exp_pos L).le
    rw [← Real.exp_add,add_sub_cancel] at h
    norm_num only [Nat.cast_ofNat] at hhi
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (sub_nonneg.mpr hlo)]
  have htr : Real.exp (B 64 u)-E u ≤ (2^13:ℝ)/(Nat.factorial 12)*u^12 := by
    let b := B 64 u
    have hb' : b ≤ 2*u := hlo.trans hL2
    have hh := Complex.exp_bound' (x:=(b:ℂ)) (n:=12) (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]; norm_num; linarith)
    have hr : |Real.exp b-∑ j ∈ Finset.range 12, b^j/j.factorial| ≤ |b|^12/(Nat.factorial 12)*2 := by
      simpa only [← Complex.ofReal_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        ← Complex.ofReal_sum, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hh
    rw [abs_of_nonneg hb] at hr
    have hp := pow_le_pow_left₀ hb hb' 12
    rw [mul_pow] at hp
    apply (le_abs_self _).trans (hr.trans ?_)
    norm_num [Nat.factorial] at hp ⊢; linarith
  have he : Real.exp (-QStar 1 x) = (1-u)*Real.exp L := by
    rw [← Real.exp_log (sub_pos.mpr hu1), ←Real.exp_add]; congr 1; dsimp [L]; ring
  rw [he]
  change 1-(1-u)*Real.exp L ≤ 1-(1-u)*E u ∧ _ ≤ (1-u)*_
  refine ⟨by have h := hE.trans (Real.exp_le_exp.mpr hlo); unfold E; gcongr,?_⟩
  have hh := mul_le_mul_of_nonneg_left (add_le_add hdiff htr) (sub_nonneg.mpr hu1.le)
  change 1-(1-u)*E u-(1-(1-u)*Real.exp L) ≤ _
  linarith

private lemma enclosure (hchecked : certificate calcExp = true) : 2.47615 ≤ V1 ∧ V1 < 2.47625 := by
  let A := fun x : ℝ => 1-(1-1/x)*E (1/x)
  let f := fun x : ℝ => 1-Real.exp (-QStar 1 x)
  let R := fun x : ℝ => (8/64)*kernel 64 x + (2^13:ℝ)/Nat.factorial 12*kernel 11 x
  have happrox := approx_integral hchecked
  obtain ⟨hA,ha,ha'⟩ := happrox
  obtain ⟨h64,i64⟩ := kernel_integral 64 (by decide)
  obtain ⟨h11,i11⟩ := kernel_integral 11 (by decide)
  have hiR : IntegrableOn R (Ioi 1) := (h64.const_mul _).add (h11.const_mul _)
  have hR : (∫ x in Ioi 1, R x) ≤ 0.00004 := by
    dsimp [R]
    rw [integral_add (h64.const_mul _) (h11.const_mul _), integral_const_mul,integral_const_mul,i64,i11]
    norm_num [Nat.factorial]
  have hbd (x : ℝ) (hx : 1 < x) : f x ≤ A x ∧ A x-f x ≤ R x := by
    obtain ⟨h1,h2⟩ := shape x hx
    exact ⟨h1, h2.trans_eq (by dsimp [R,kernel]; ring)⟩
  let s := fun x : ℝ => ∑' j : ℕ, (j:ℝ)/((j:ℝ)+1)^2 * x^(-((j:ℤ)+1))
  have hE (x : ℝ) (hx : 1 < x) : s x = QStar 1 x := (single_unit_series x hx).2.2.2.tsum_eq
  have hm : Measurable (fun x : ℝ => 1-Real.exp (-s x)) := by
    unfold s
    apply measurable_const.sub
    exact Real.measurable_exp.comp ((Measurable.tsum (fun j => by fun_prop)).neg)
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Ioi 1)) := by
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    change 1-Real.exp (-s x) = _; rw [hE x hx]
  have hf0 (x : ℝ) (hx : 1 < x) : 0 ≤ f x := by
    have hq : 0 ≤ QStar 1 x := by
      rw [← hE x hx]; apply tsum_nonneg
      intro j
      have : 0 < x := by linarith
      positivity
    exact sub_nonneg.mpr ((Real.exp_le_one_iff).2 (neg_nonpos.mpr hq))
  have hiF : IntegrableOn f (Ioi 1) := by
    apply hA.mono' hfmeas
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hf0 x hx)]; exact (hbd x hx).1
  have hupper : (∫ x in Ioi 1, f x) ≤ ∫ x in Ioi 1, A x :=
    setIntegral_mono_on hiF hA measurableSet_Ioi (fun x hx => (hbd x hx).1)
  have hlower : (∫ x in Ioi 1, A x-f x) ≤ ∫ x in Ioi 1, R x :=
    setIntegral_mono_on (hA.sub hiF) hiR measurableSet_Ioi (fun x hx => (hbd x hx).2)
  rw [integral_sub hA hiF] at hlower
  change 0.47620296 ≤ (∫ x in Ioi 1, A x) at ha
  change (∫ x in Ioi 1, A x) ≤ 0.47620297 at ha'
  change _ ≤ 2+(∫ x in Ioi 1, f x) ∧ 2+(∫ x in Ioi 1, f x) < _
  constructor <;> linarith

set_option maxRecDepth 8192 in
private theorem checked : certificate calcExp = true := by decide +kernel


end Enclosure

theorem solution : 2.47615 ≤ V1 ∧ V1 < 2.47625 := Enclosure.enclosure Enclosure.checked
