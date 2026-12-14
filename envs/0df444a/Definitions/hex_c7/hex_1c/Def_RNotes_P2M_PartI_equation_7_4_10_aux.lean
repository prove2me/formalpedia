-- Prove2me | Definitions.hex_c7.hex_1c.Def_RNotes_P2M_PartI_equation_7_4_10_aux
-- name    : RNotes_P2M_PartI_equation_7_4_10_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:32:57.117796+00:00
-- url     : https://prove2.me/theorems/c71c0091-7165-59da-9a69-4c755364d61b
-- title:
--   Lost Notebook formalization support module P2M.PartI.equation_7_4_10_aux
-- statement:
--   Support module `RNotes.P2M.PartI.equation_7_4_10_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 33 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.equation_7_4_10_aux of the rnote repository at d8d674d3.

import Definitions.hex_5c.hex_d8.Def_RNotes_P2M_PartI_entry_7_4_1_factors
import Definitions.hex_9a.hex_40.Def_RNotes_P2M_PartI_entry_7_4_1_all_orders_aux_r3
import Definitions.hex_ce.hex_b0.Def_RNotes_P2M_PartI_entry_7_4_1_formal_factors
import Definitions.hex_70.hex_f0.Def_RamanujanLostNotebook_PartI_ch07_ch07RSextic
import Definitions.hex_52.hex_a7.Def_RamanujanLostNotebook_PartI_ch07_ch07RLog
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_5d.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Leading
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary file for `equation_7_4_10` (Andrews–Berndt LN I, (7.4.10)).
Part B: the full-domain contraction for the formal truncation.
Part C: from `log(app/ρ)` to the closed-form polynomial `L`.
-/
namespace RamanujanLostNotebook.PartI.Eq7410
open Filter Topology Asymptotics Set
open scoped BigOperators
open RNotes.PartI.Chapter07.Entry_7_4_1

noncomputable section

open RamanujanLostNotebook.PartI.FormalFactorsAux
open PowerSeries

/-- B1: `√(1+4b) > 0` for `b > -1/4`. -/
lemma sqrt_pos_of (b : ℝ) (hb : -1/4 < b) : 0 < Real.sqrt (1+4*b) := by
  apply Real.sqrt_pos.2; linarith

/-- B1: `par (√(1+4b)) = b`. -/
lemma tpar_sqrt (b : ℝ) (hb : -1/4 < b) : par (Real.sqrt (1+4*b)) = b := by
  unfold par
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- B1: `shift (√(1+4b)) x = √(1+4 b e^{-x})`. -/
lemma tshift_sqrt (b x : ℝ) (hb : -1/4 < b) :
    shift (Real.sqrt (1+4*b)) x = Real.sqrt (1+4*(b*Real.exp (-x))) := by
  unfold shift
  rw [Real.sq_sqrt (by linarith)]
  congr 1
  ring

/-- B1: `leadR (√(1+4b)) = leadingFactor b`. -/
lemma tlead_sqrt (b : ℝ) : leadR (Real.sqrt (1+4*b)) = leadingFactor b := by
  rfl

/-- B2: uniform defect bound on a general compact `t`-interval. -/
theorem defect_uniform_full (S F : PS) (hS : constantCoeff S = gen)
    (hSq : S^2 = 1 + PowerSeries.C (4*alpha) * ch07ExpNegX)
    (hF : constantCoeff F = c0)
    (hEq : F + PowerSeries.C alpha * ch07ExpNegX * F * ch07SeriesSubst S F = 1)
    (N : ℕ) (tl tu : ℝ) (htl : 0 < tl) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc tl tu, ∀ x ∈ Icc (0:ℝ) 1,
      |defectR F N (t,x)| ≤ M * x^(N+1) := by
  let J : Set (ℝ×ℝ) := Icc tl tu ×ˢ Icc (0:ℝ) 1
  have hJ : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hr (t : ℝ) (ht : 0<t) := fraction_regular S F hS hSq hF hEq t ht
  have ha : ∀ z∈J, AnalyticAt ℝ (defectR F N) z := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have ht0 : 0 < t := htl.trans_le ht.1
    apply defect_analytic F N hr t x ht0
    have hq := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
    have hqp := Real.exp_pos (-x)
    by_cases ht1 : 1 ≤ t
    · have h : 0 ≤ t^2 - 1 := by nlinarith
      nlinarith [mul_nonneg h hqp.le]
    · have h : t^2 - 1 < 0 := by nlinarith
      have h2 : t^2 - 1 ≤ (t^2-1)*Real.exp (-x) := by
        simpa using mul_le_mul_of_nonpos_left hq h.le
      nlinarith [sq_pos_of_ne_zero (by linarith : t ≠ 0)]
  have hc : ContinuousOn (xjet (defectR F N) (N+1)) J :=
    fun z hz => (xjet_analytic (ha z hz) (N+1)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hJ.exists_bound_of_continuousOn hc
  refine ⟨max M 0/(N.factorial:ℝ),by positivity,?_⟩
  intro t ht x hx
  let f : ℝ→ℝ := fun y => defectR F N (t,y)
  have hf (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : ContDiffAt ℝ (N+1) f y :=
    (ha (t,y) ⟨ht,hy⟩).along_snd.contDiffAt
  have hfo : ContDiffOn ℝ (N+1) f (Icc (0:ℝ) 1) :=
    fun y hy => (hf y hy).contDiffWithinAt
  have h0 : (0:ℝ)∈Icc 0 1 := by norm_num
  have hu : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hzero (j : ℕ) (hj : j≤N) :
      iteratedDerivWithin j f (Icc (0:ℝ) 1) 0=0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf 0 h0).of_le (by exact_mod_cast Nat.le_succ_of_le hj)) h0]
    exact defect_jet_zero S F hS hSq hF hEq N j hj t (htl.trans_le ht.1)
  have hpoly : taylorWithinEval f N (Icc (0:ℝ) 1) 0 x=0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (by have := Finset.mem_range.mp hj; omega)]
    simp
  have hbound (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (N+1) f (Icc (0:ℝ) 1) y‖ ≤ max M 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf y hy) hy]
    rw [show iteratedDeriv (N+1) f y=xjet (defectR F N) (N+1) (t,y) from
      xjet_eq _ t y (ha (t,y) ⟨ht,hy⟩)]
    exact (hM (t,y) ⟨ht,hy⟩).trans (le_max_left _ _)
  have he := taylor_mean_remainder_bound (n := N) (by norm_num : (0:ℝ)≤1) hfo hx hbound
  simp only [hpoly,sub_zero,Real.norm_eq_abs] at he
  change |f x|≤_
  calc
    _ ≤ max M 0*x^(N+1)/(N.factorial:ℝ) := he
    _ = _ := by ring

/-- B3: uniform value bound for the formal truncation. -/
theorem app_uniform_full (S : PS) (hS : constantCoeff S = gen)
    (hSq : S^2 = 1 + PowerSeries.C (4*alpha) * ch07ExpNegX)
    (F : PS) (hF : constantCoeff F = c0)
    (hEq : F + PowerSeries.C alpha * ch07ExpNegX * F * ch07SeriesSubst S F = 1)
    (N : ℕ) (l u : ℝ) (hl : -1/4 < l) (hu : 0 ≤ u) :
    ∀ᶠ x in atZeroPos, ∀ b ∈ Icc l u,
      app F N (Real.sqrt (1+4*b)) x ∈ Icc (1/(2+2*u)) 2 := by
  have hr (t : ℝ) (ht : 0<t) : RegularPS t F :=
    fraction_regular S F hS hSq hF hEq t ht
  have h := Entry741AllOrders.compact_eventually (J := Icc l u) isCompact_Icc
    (P := fun z : ℝ×ℝ => app F N (Real.sqrt (1+4*z.1)) z.2 ∈ Icc (1/(2+2*u)) 2)
    (fun b hb => by
      have hb0 : 0 < Real.sqrt (1+4*b) := sqrt_pos_of b (hl.trans_le hb.1)
      have h12 : ContinuousAt (fun z : ℝ×ℝ => (Real.sqrt (1+4*z.1), z.2)) (b,0) := by
        apply ContinuousAt.prodMk
        · exact Real.continuous_sqrt.continuousAt.comp (by fun_prop)
        · exact continuousAt_snd
      have hcont : ContinuousAt (fun z : ℝ×ℝ => app F N (Real.sqrt (1+4*z.1)) z.2) (b,0) :=
        ContinuousAt.comp (f := fun z : ℝ×ℝ => (Real.sqrt (1+4*z.1), z.2)) (x := (b,0))
          (app_analytic F N hr (Real.sqrt (1+4*b)) 0 hb0).continuousAt h12
      have hh : app F N (Real.sqrt (1+4*b)) 0 = leadingFactor b := by
        rw [app_zero F N hF (Real.sqrt (1+4*b)) hb0, tlead_sqrt]
      have hbnd := Entry741AllOrders.lead_bounds hl hu hb
      have h1 : 1/(2+2*u) < leadingFactor b := hbnd.1
      have h2 : leadingFactor b < 2 := hbnd.2
      have hgt : ∀ᶠ z in nhds (b,0),
          (fun z : ℝ×ℝ => app F N (Real.sqrt (1+4*z.1)) z.2) z > 1/(2+2*u) :=
        hcont.eventually (eventually_gt_nhds (by
          change 1/(2+2*u) < app F N (Real.sqrt (1+4*b)) 0
          rw [hh]; exact h1))
      have hlt : ∀ᶠ z in nhds (b,0),
          (fun z : ℝ×ℝ => app F N (Real.sqrt (1+4*z.1)) z.2) z < 2 :=
        hcont.eventually (eventually_lt_nhds (by
          change app F N (Real.sqrt (1+4*b)) 0 < 2
          rw [hh]; exact h2))
      filter_upwards [hgt, hlt] with z hz hz'
      exact ⟨hz.le, hz'.le⟩)
  exact h.filter_mono nhdsWithin_le_nhds

/-- B4: the full contraction for an abstract approximant. -/
theorem log_error_gen (A : ℝ → ℝ → ℝ) (n : ℕ) (a : ℝ) (ha : -1/4 < a)
    (hA : ∀ᶠ x in atZeroPos, ∀ b ∈ Icc (min a 0) (max a 0),
      A b x ∈ Icc (1/(2+2*max a 0)) 2)
    (hD : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atZeroPos, ∀ b ∈ Icc (min a 0) (max a 0),
      |A b x * (1 + b * Real.exp (-x) * A (b * Real.exp (-x)) x) - 1| ≤ C * x^(n+1)) :
    (fun x => Real.log (R a x) - Real.log (A a x)) =O[atZeroPos] (fun x : ℝ => x^(n+1)) := by
  let l := min a 0
  let u := max a 0
  let m := 1/(2+2*u)
  let q := Entry741AllOrders.rho l u
  have hl : -1/4<l := lt_min ha (by norm_num)
  have hl0 : l≤0 := min_le_right _ _
  have hu : 0≤u := le_max_right _ _
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨C,hC,hD0⟩ := hD
  have hq := Entry741AllOrders.rho_bounds hl hl0 hu
  refine IsBigO.of_bound ((1+2/m)*C/(1-q)) ?_
  filter_upwards [hA,hD0,self_mem_nhdsWithin] with x hA hD hx
  have hx' : 0<x := hx
  let b : ℕ→ℝ := fun j => a*Real.exp (-x)^j
  have hb0 : b 0=a := by simp [b]
  have hbs (j : ℕ) : b (j+1)=Entry741AllOrders.p741shift (b j) x := by
    simp [b,Entry741AllOrders.p741shift,pow_succ,mul_assoc]
  have hb (j : ℕ) : b j∈Icc l u := by
    induction j with
    | zero => rw [hb0]; exact ⟨min_le_left _ _,le_max_left _ _⟩
    | succ j ih => rw [hbs]; exact Entry741AllOrders.shift_mem hl0 hu ih hx'.le
  have hR (j : ℕ) : R (b j) x∈Icc m 2 := Entry741AllOrders.R_bounds hl hu (hb j) hx'
  have hP (j : ℕ) : A (b j) x∈Icc m 2 := hA _ (hb j)
  let e : ℕ→ℝ := fun j => |Real.log (R (b j) x)-Real.log (A (b j) x)|
  have hK (j : ℕ) : e j≤Real.log 2-Real.log m := by
    have h1 := Real.log_le_log hm (hR j).1
    have h2 := Real.log_le_log (hm.trans_le (hR j).1) (hR j).2
    have h3 := Real.log_le_log hm (hP j).1
    have h4 := Real.log_le_log (hm.trans_le (hP j).1) (hP j).2
    dsimp [e]
    rw [abs_le]
    constructor <;> linarith
  have hstep (j : ℕ) : e j≤q*e (j+1)+(1+2/m)*C*x^(n+1) := by
    let A1 := A (b j) x
    let S1 := A (b (j+1)) x
    let T1 := R (b (j+1)) x
    let D1 := A (b j) x * (1 + b j * Real.exp (-x) * A (b (j+1)) x) - 1
    have hDe : 1+D1=A1*(1+b (j+1)*S1) := by
      dsimp only [D1,A1,S1]
      rw [hbs, Entry741AllOrders.p741shift]
      ring
    have hdp := Entry741AllOrders.denom_bound hl hl0 (hb (j+1)).1
      (show S1∈Icc (0:ℝ) 2 from ⟨(hm.trans_le (hP (j+1)).1).le,(hP (j+1)).2⟩)
    have hdt := Entry741AllOrders.denom_bound hl hl0 (hb (j+1)).1
      (show T1∈Icc (0:ℝ) 2 from ⟨(hm.trans_le (hR (j+1)).1).le,(hR (j+1)).2⟩)
    have hY : m/2≤1+D1 := by
      rw [hDe]
      have hle : 1/2≤1+b (j+1)*S1 := by linarith only [hl,hdp.1]
      have h := mul_le_mul (hP j).1 hle (by norm_num : (0:ℝ)≤1/2)
        (hm.trans_le (hP j).1).le
      change m * (1/2) ≤ A1 * (1+b (j+1)*S1) at h
      linarith only [h]
    have hRlog : Real.log (R (b j) x)= -Real.log (1+b (j+1)*T1) := by
      rw [Entry741AllOrders.p741R_eq _ _ (hl.trans_le (hb j).1) hx',← hbs,
        Real.log_div one_ne_zero hdt.2.ne',Real.log_one,zero_sub]
    have hPlog : Real.log A1+Real.log (1+b (j+1)*S1)=Real.log (1+D1) := by
      rw [hDe,Real.log_mul (hm.trans_le (hP j).1).ne' hdp.2.ne']
    have hL := Entry741AllOrders.log_step_lipschitz hl hl0 hu (hb (j+1)) hm (hR (j+1)) (hP (j+1))
    have hLD := Entry741AllOrders.log_bound hm hY
    have hDb : |D1|≤C*x^(n+1) := by
      dsimp only [D1]
      rw [hbs, Entry741AllOrders.p741shift]
      exact hD (b j) (hb j)
    have hC' : 0≤1+2/m := by positivity
    have he : Real.log (R (b j) x)-Real.log A1 =
        (-Real.log (1+b (j+1)*T1))-(-Real.log (1+b (j+1)*S1))-Real.log (1+D1) := by
      rw [hRlog]
      linarith only [hPlog]
    change |Real.log (R (b j) x)-Real.log A1|≤_
    rw [he]
    calc
      _ ≤ |(-Real.log (1+b (j+1)*T1))-(-Real.log (1+b (j+1)*S1))|+|Real.log (1+D1)| :=
        abs_sub _ _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hDb hC'
        have hLD' : |Real.log (1+D1)|≤(1+2/m)*|D1| := by
          simpa only [add_sub_cancel_left] using hLD
        change |(-Real.log (1+b (j+1)*T1))-(-Real.log (1+b (j+1)*S1))|+|Real.log (1+D1)|≤
          q*|Real.log T1-Real.log S1|+(1+2/m)*C*x^(n+1)
        calc
          _ ≤ q*|Real.log T1-Real.log S1|+(1+2/m)*|D1| := add_le_add hL hLD'
          _ ≤ _ := by nlinarith only [h]
  have h := Entry741AllOrders.p741orbit_bound q ((1+2/m)*C*x^(n+1)) (Real.log 2-Real.log m)
    hq.1 hq.2 (by positivity) e hK hstep
  have he : e 0≤((1+2/m)*C/(1-q))*x^(n+1) := by
    calc
      _ ≤ ((1+2/m)*C*x^(n+1))/(1-q) := h
      _ = _ := by ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx'.le _)]
  simpa only [e,hb0] using he

/-- B5: the contraction with the formal truncation. -/
theorem formal_log_error (S : PS) (hS : constantCoeff S = gen)
    (hSq : S^2 = 1 + PowerSeries.C (4*alpha) * ch07ExpNegX)
    (F : PS) (hF : constantCoeff F = c0)
    (hEq : F + PowerSeries.C alpha * ch07ExpNegX * F * ch07SeriesSubst S F = 1)
    (a : ℝ) (ha : -1/4 < a) :
    (fun x => ch07RLog a x - Real.log (app F 6 (Real.sqrt (1+4*a)) x / ch07Leading a))
      =O[atZeroPos] (fun x : ℝ => x^7) := by
  have hA : ∀ᶠ x in atZeroPos, ∀ b ∈ Icc (min a 0) (max a 0),
      app F 6 (Real.sqrt (1+4*b)) x ∈ Icc (1/(2+2*max a 0)) 2 :=
    app_uniform_full S hS hSq F hF hEq 6 (min a 0) (max a 0) (lt_min ha (by norm_num)) (le_max_right _ _)
  have hD : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atZeroPos, ∀ b ∈ Icc (min a 0) (max a 0),
      |app F 6 (Real.sqrt (1+4*b)) x *
        (1 + b * Real.exp (-x) * app F 6 (Real.sqrt (1+4*(b*Real.exp (-x)))) x) - 1| ≤ C * x^(6+1) := by
    obtain ⟨M, hM0, hM⟩ := defect_uniform_full S F hS hSq hF hEq 6
      (Real.sqrt (1+4*min a 0)) (Real.sqrt (1+4*max a 0))
      (sqrt_pos_of _ (lt_min ha (by norm_num)))
    refine ⟨M, hM0, ?_⟩
    filter_upwards [(show Ioc (0:ℝ) 1 ∈ atZeroPos from Ioc_mem_nhdsGT (by norm_num))] with x hx b hb
    have hb0 : -1/4 < b := (lt_min ha (by norm_num)).trans_le hb.1
    have ht : Real.sqrt (1+4*b) ∈ Icc (Real.sqrt (1+4*min a 0)) (Real.sqrt (1+4*max a 0)) := by
      constructor
      · exact Real.sqrt_le_sqrt (by linarith [hb.1])
      · exact Real.sqrt_le_sqrt (by linarith [hb.2])
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have h := hM _ ht x hx'
    rw [defectR, tpar_sqrt b hb0, tshift_sqrt b x hb0] at h
    simpa using h
  have h1 := log_error_gen (fun b x => app F 6 (Real.sqrt (1+4*b)) x) 6 a ha hA hD
  refine h1.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hA] with x hx hA
  have hx' : 0 < x := hx
  have hR := (Entry741AllOrders.p741bridge a x ha hx').1
  have hRpos := Entry741AllOrders.p741R_pos a x ha hx'
  have hlead := Entry741Jets.lead_pos a
  have ha' : a ∈ Icc (min a 0) (max a 0) := ⟨min_le_left _ _, le_max_left _ _⟩
  have happ : 0 < app F 6 (Real.sqrt (1+4*a)) x :=
    lt_of_lt_of_le (by positivity : (0:ℝ) < 1/(2+2*max a 0)) (hA a ha').1
  unfold ch07RLog
  rw [hR]
  change Real.log (R a x) - Real.log (app F 6 (Real.sqrt (1+4*a)) x) =
    Real.log (R a x / leadingFactor a) - Real.log (app F 6 (Real.sqrt (1+4*a)) x / leadingFactor a)
  rw [Real.log_div hRpos.ne' hlead.ne', Real.log_div happ.ne' hlead.ne']
  ring

/-- C1: the six real log coefficients. -/
def cR (t : ℝ) : ℕ → ℝ
  | 1 => ((t^2-1)/4)/t^2
  | 2 => -(((t^2-1)/4)*(1-(t^2-1)/4))/(2*t^5)
  | 3 => ((t^2-1)/4)*(1-(t^2-1)/4)*(1-14*((t^2-1)/4))/(6*t^8)
  | 4 => -(((t^2-1)/4)*(1-(t^2-1)/4)*(1-66*((t^2-1)/4)+378*((t^2-1)/4)^2-20*((t^2-1)/4)^3))/(24*t^11)
  | 5 => ((t^2-1)/4)*(1-(t^2-1)/4)*(1-230*((t^2-1)/4)+4860*((t^2-1)/4)^2-17000*((t^2-1)/4)^3+1984*((t^2-1)/4)^4)/(120*t^14)
  | 6 => -(((t^2-1)/4)*(1-(t^2-1)/4)*(1-726*((t^2-1)/4)+40530*((t^2-1)/4)^2-455740*((t^2-1)/4)^3+1155960*((t^2-1)/4)^4-211776*((t^2-1)/4)^5+976*((t^2-1)/4)^6))/(720*t^17)
  | _ => 0

lemma lc_val_1 (t : ℝ) (ht : 0 < t) : V t (lc 1) (cR t 1) := by
  simp only [lc, cR]
  exact (v_alpha t).div ((v_gen t).pow 2) (pow_ne_zero 2 ht.ne')

lemma lc_val_2 (t : ℝ) (ht : 0 < t) : V t (lc 2) (cR t 2) := by
  simp only [lc, cR]
  have ha := v_alpha t
  have hsub : V t (1-alpha) (1-(t^2-1)/4) := (v_one t).sub ha
  have hnum : V t (-(alpha*(1-alpha))) (-(((t^2-1)/4)*(1-(t^2-1)/4))) :=
    (ha.mul hsub).neg
  have hden : V t ((2:K)*gen^5) (2*t^5) := (v_nat t 2).mul ((v_gen t).pow 5)
  exact hnum.div hden (by positivity)

lemma lc_val_3 (t : ℝ) (ht : 0 < t) : V t (lc 3) (cR t 3) := by
  simp only [lc, cR]
  have ha := v_alpha t
  have hsub : V t (1-alpha) (1-(t^2-1)/4) := (v_one t).sub ha
  have h14 : V t (1-14*alpha) (1-14*((t^2-1)/4)) := by
    simpa using (v_one t).sub ((v_nat t 14).mul ha)
  have hnum : V t (alpha*(1-alpha)*(1-14*alpha))
      (((t^2-1)/4)*(1-(t^2-1)/4)*(1-14*((t^2-1)/4))) := (ha.mul hsub).mul h14
  have hden : V t ((6:K)*gen^8) (6*t^8) := (v_nat t 6).mul ((v_gen t).pow 8)
  exact hnum.div hden (by positivity)

lemma lc_val_4 (t : ℝ) (ht : 0 < t) : V t (lc 4) (cR t 4) := by
  simp only [lc, cR]
  have ha := v_alpha t
  have hsub : V t (1-alpha) (1-(t^2-1)/4) := (v_one t).sub ha
  have hp : V t (1-66*alpha+378*alpha^2-20*alpha^3)
      (1-66*((t^2-1)/4)+378*((t^2-1)/4)^2-20*((t^2-1)/4)^3) := by
    have h1 : V t (66*alpha) (66*((t^2-1)/4)) := (v_nat t 66).mul ha
    have h2 : V t (378*alpha^2) (378*((t^2-1)/4)^2) := (v_nat t 378).mul (ha.pow 2)
    have h3 : V t (20*alpha^3) (20*((t^2-1)/4)^3) := (v_nat t 20).mul (ha.pow 3)
    exact (((v_one t).sub h1).add h2).sub h3
  have hnum : V t (alpha*(1-alpha)*(1-66*alpha+378*alpha^2-20*alpha^3))
      (((t^2-1)/4)*(1-(t^2-1)/4)*(1-66*((t^2-1)/4)+378*((t^2-1)/4)^2-20*((t^2-1)/4)^3)) :=
    (ha.mul hsub).mul hp
  have hden : V t ((24:K)*gen^11) (24*t^11) := (v_nat t 24).mul ((v_gen t).pow 11)
  exact hnum.neg.div hden (by positivity)

lemma lc_val_5 (t : ℝ) (ht : 0 < t) : V t (lc 5) (cR t 5) := by
  simp only [lc, cR]
  have ha := v_alpha t
  have hsub : V t (1-alpha) (1-(t^2-1)/4) := (v_one t).sub ha
  have hp : V t (1-230*alpha+4860*alpha^2-17000*alpha^3+1984*alpha^4)
      (1-230*((t^2-1)/4)+4860*((t^2-1)/4)^2-17000*((t^2-1)/4)^3+1984*((t^2-1)/4)^4) := by
    have h1 : V t (230*alpha) (230*((t^2-1)/4)) := (v_nat t 230).mul ha
    have h2 : V t (4860*alpha^2) (4860*((t^2-1)/4)^2) := (v_nat t 4860).mul (ha.pow 2)
    have h3 : V t (17000*alpha^3) (17000*((t^2-1)/4)^3) := (v_nat t 17000).mul (ha.pow 3)
    have h4 : V t (1984*alpha^4) (1984*((t^2-1)/4)^4) := (v_nat t 1984).mul (ha.pow 4)
    exact ((((v_one t).sub h1).add h2).sub h3).add h4
  have hnum : V t (alpha*(1-alpha)*(1-230*alpha+4860*alpha^2-17000*alpha^3+1984*alpha^4))
      (((t^2-1)/4)*(1-(t^2-1)/4)*(1-230*((t^2-1)/4)+4860*((t^2-1)/4)^2-17000*((t^2-1)/4)^3+1984*((t^2-1)/4)^4)) :=
    (ha.mul hsub).mul hp
  have hden : V t ((120:K)*gen^14) (120*t^14) := (v_nat t 120).mul ((v_gen t).pow 14)
  exact hnum.div hden (by positivity)

lemma lc_val_6 (t : ℝ) (ht : 0 < t) : V t (lc 6) (cR t 6) := by
  simp only [lc, cR]
  have ha := v_alpha t
  have hsub : V t (1-alpha) (1-(t^2-1)/4) := (v_one t).sub ha
  have hp : V t (1-726*alpha+40530*alpha^2-455740*alpha^3+1155960*alpha^4-211776*alpha^5+976*alpha^6)
      (1-726*((t^2-1)/4)+40530*((t^2-1)/4)^2-455740*((t^2-1)/4)^3+1155960*((t^2-1)/4)^4-211776*((t^2-1)/4)^5+976*((t^2-1)/4)^6) := by
    have h1 : V t (726*alpha) (726*((t^2-1)/4)) := (v_nat t 726).mul ha
    have h2 : V t (40530*alpha^2) (40530*((t^2-1)/4)^2) := (v_nat t 40530).mul (ha.pow 2)
    have h3 : V t (455740*alpha^3) (455740*((t^2-1)/4)^3) := (v_nat t 455740).mul (ha.pow 3)
    have h4 : V t (1155960*alpha^4) (1155960*((t^2-1)/4)^4) := (v_nat t 1155960).mul (ha.pow 4)
    have h5 : V t (211776*alpha^5) (211776*((t^2-1)/4)^5) := (v_nat t 211776).mul (ha.pow 5)
    have h6 : V t (976*alpha^6) (976*((t^2-1)/4)^6) := (v_nat t 976).mul (ha.pow 6)
    exact ((((((v_one t).sub h1).add h2).sub h3).add h4).sub h5).add h6
  have hnum : V t (alpha*(1-alpha)*(1-726*alpha+40530*alpha^2-455740*alpha^3+1155960*alpha^4-211776*alpha^5+976*alpha^6))
      (((t^2-1)/4)*(1-(t^2-1)/4)*(1-726*((t^2-1)/4)+40530*((t^2-1)/4)^2-455740*((t^2-1)/4)^3+1155960*((t^2-1)/4)^4-211776*((t^2-1)/4)^5+976*((t^2-1)/4)^6)) :=
    (ha.mul hsub).mul hp
  have hden : V t ((720:K)*gen^17) (720*t^17) := (v_nat t 720).mul ((v_gen t).pow 17)
  exact hnum.neg.div hden (by positivity)

lemma lc_val (t : ℝ) (ht : 0 < t) (n : ℕ) : V t (lc n) (cR t n) := by
  by_cases h : n ≤ 6
  · interval_cases n
    · simp only [lc, cR]; exact v_zero t
    · simpa using lc_val_1 t ht
    · simpa using lc_val_2 t ht
    · simpa using lc_val_3 t ht
    · simpa using lc_val_4 t ht
    · simpa using lc_val_5 t ht
    · simpa using lc_val_6 t ht
  · have hn : 7 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hlc : lc (7+k) = 0 := by
      rw [show 7+k = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (k))))))) by omega]
      rfl
    have hcr : cR t (7+k) = 0 := by
      rw [show 7+k = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (k))))))) by omega]
      rfl
    rw [hlc, hcr]
    exact v_zero t

/-- C1 corollary: `Lhat` is regular at `t`. -/
lemma lhat_regular (t : ℝ) (ht : 0 < t) : RegularPS t Lhat := by
  intro n
  rw [coeff_Lhat]
  exact ((v_nat t (n+1)).mul (lc_val t ht (n+1))).1

/-- C2: the log-check identity over `ℝ`. -/
lemma log_check_real (S : PS) (hS : constantCoeff S = gen)
    (hSq : S^2 = 1 + PowerSeries.C (4*alpha) * ch07ExpNegX)
    (F : PS) (hF : constantCoeff F = c0)
    (hEq : F + PowerSeries.C alpha * ch07ExpNegX * F * ch07SeriesSubst S F = 1)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : k ≤ 5) :
    PowerSeries.coeff k (PowerSeries.derivative ℝ (sp t F)) =
      PowerSeries.coeff k (sp t Lhat * sp t F) := by
  have hr : RegularPS t F := fraction_regular S F hS hSq hF hEq t ht
  have h1 : V t (PowerSeries.coeff k (PowerSeries.derivative K F))
      (PowerSeries.coeff k (PowerSeries.derivative ℝ (sp t F))) :=
    ((rel_sp hr).derivative) k
  have h2 : V t (PowerSeries.coeff k (Lhat*F))
      (PowerSeries.coeff k (sp t Lhat * sp t F)) :=
    ((rel_sp (lhat_regular t ht)).mul (rel_sp hr)) k
  have hEq' : PowerSeries.coeff k (Lhat*F) = PowerSeries.coeff k (PowerSeries.derivative K F) :=
    log_check S F hS hSq hF hEq k hk
  rw [hEq'] at h2
  exact v_unique h1 h2

/-- C3: the polynomial defect. -/
noncomputable def Pp (F : PS) (t : ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range 7, Polynomial.C (ev t (PowerSeries.coeff i F)) * Polynomial.X ^ i

noncomputable def Lq (t : ℝ) : Polynomial ℝ :=
  ∑ n ∈ Finset.Icc 1 6, Polynomial.C (cR t n) * Polynomial.X ^ n

noncomputable def Qp (F : PS) (t : ℝ) : Polynomial ℝ :=
  Polynomial.derivative (Pp F t) - Polynomial.derivative (Lq t) * Pp F t

lemma Pp_eval (F : PS) (t x : ℝ) (hr : RegularPS t F) :
    (Pp F t).eval x = app F 6 t x := by
  simp [Pp, app, Polynomial.eval_finsetSum]

lemma Pp_coeff (F : PS) (t : ℝ) (n : ℕ) (hn : n ≤ 6) :
    Polynomial.coeff (Pp F t) n = ev t (PowerSeries.coeff n F) := by
  simp only [Pp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

lemma Lq_coeff (t : ℝ) (n : ℕ) (hn : n ∈ Finset.Icc 1 6) :
    Polynomial.coeff (Lq t) n = cR t n := by
  simp only [Lq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_ite_eq_of_mem _ _ _ hn

lemma coeff_derivative_Pp (F : PS) (t : ℝ) (k : ℕ) (hk : k ≤ 5) :
    Polynomial.coeff (Polynomial.derivative (Pp F t)) k =
      ev t (PowerSeries.coeff (k+1) F) * (k+1) := by
  rw [Polynomial.coeff_derivative, Pp_coeff F t (k+1) (by omega)]

lemma coeff_derivative_Lq (t : ℝ) (k : ℕ) (hk : k ≤ 5) :
    Polynomial.coeff (Polynomial.derivative (Lq t)) k =
      cR t (k+1) * (k+1) := by
  rw [Polynomial.coeff_derivative, Lq_coeff t (k+1) (by
    rw [Finset.mem_Icc]
    omega)]

lemma coeff_sp_Lhat (t : ℝ) (ht : 0 < t) (k : ℕ) :
    PowerSeries.coeff k (sp t Lhat) = cR t (k+1) * (k+1) := by
  have h1 := (v_nat t (k+1)).mul (lc_val t ht (k+1))
  simp only [sp, PowerSeries.coeff_mk, coeff_Lhat]
  exact h1.2.trans (by push_cast; ring)

lemma coeff_Pp_sp (F : PS) (t : ℝ) (n : ℕ) (hn : n ≤ 6) :
    Polynomial.coeff (Pp F t) n = PowerSeries.coeff n (sp t F) := by
  rw [Pp_coeff F t n hn]
  simp only [sp, PowerSeries.coeff_mk]

lemma coeff_prod_eq (F : PS) (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : k ≤ 5) :
    Polynomial.coeff (Polynomial.derivative (Lq t) * Pp F t) k
      = PowerSeries.coeff k (sp t Lhat * sp t F) := by
  rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ 5 := by omega
  have hp2 : p.2 ≤ 5 := by omega
  rw [coeff_derivative_Lq t p.1 hp1, coeff_Pp_sp F t p.2 (by omega),
      coeff_sp_Lhat t ht p.1]

lemma Qp_dvd (S : PS) (hS : constantCoeff S = gen)
    (hSq : S^2 = 1 + PowerSeries.C (4*alpha) * ch07ExpNegX)
    (F : PS) (hF : constantCoeff F = c0)
    (hEq : F + PowerSeries.C alpha * ch07ExpNegX * F * ch07SeriesSubst S F = 1)
    (t : ℝ) (ht : 0 < t) : Polynomial.X ^ 6 ∣ Qp F t := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  have hk5 : k ≤ 5 := by omega
  have h1 := coeff_derivative_Pp F t k hk5
  have h2 := coeff_prod_eq F t ht k hk5
  have h3 : PowerSeries.coeff k (PowerSeries.derivative ℝ (sp t F)) =
      ev t (PowerSeries.coeff (k+1) F) * (k+1) := by
    rw [PowerSeries.coeff_derivative]
    simp only [sp, PowerSeries.coeff_mk]
  have h4 := log_check_real S hS hSq F hF hEq t ht k hk5
  unfold Qp
  rw [Polynomial.coeff_sub, h1, h2, ← h4, h3]
  ring

/-- C4: the log expansion of the truncation. -/
theorem log_app_expansion (S : PS) (hS : constantCoeff S = gen)
    (hSq : S^2 = 1 + PowerSeries.C (4*alpha) * ch07ExpNegX)
    (F : PS) (hF : constantCoeff F = c0)
    (hEq : F + PowerSeries.C alpha * ch07ExpNegX * F * ch07SeriesSubst S F = 1)
    (t : ℝ) (ht : 0 < t) :
    (fun x => Real.log (app F 6 t x / (2/(1+t))) - (Lq t).eval x)
      =O[atZeroPos] (fun x : ℝ => x^7) := by
  obtain ⟨Q', hQ'⟩ := Qp_dvd S hS hSq F hF hEq t ht
  let P := Pp F t
  let L := Lq t
  let ρ : ℝ := 2/(1+t)
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hP0 : P.eval 0 = ρ := by
    dsimp [P, ρ]
    rw [Pp_eval F t 0 (fraction_regular S F hS hSq hF hEq t ht)]
    exact app_zero F 6 hF t ht
  have hL0 : L.eval 0 = 0 := by
    dsimp [L]
    rw [Lq, Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro n hn
    have hn1 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    simp [hn1]
  have hev0 : ∀ᶠ y in nhds (0:ℝ), ρ/2 ≤ P.eval y := by
    have hcont : ContinuousAt (fun y => P.eval y) 0 := P.continuous.continuousAt
    have hlt : ρ/2 < P.eval 0 := by rw [hP0]; linarith
    exact hcont.eventually (Ici_mem_nhds hlt)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev0
  have hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Set.Icc (0:ℝ) 1, |Q'.eval y| ≤ K := by
    have hc : ContinuousOn (fun y => Q'.eval y) (Set.Icc (0:ℝ) 1) :=
      Q'.continuous.continuousOn
    obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).exists_bound_of_continuousOn hc
    exact ⟨max K 0, le_max_right _ _, fun y hy => (hK y hy).trans (le_max_left _ _)⟩
  obtain ⟨K, hK0, hK⟩ := hK
  have hderiv : ∀ y : ℝ, 0 < P.eval y →
      HasDerivAt (fun y => Real.log (P.eval y / ρ) - L.eval y)
        ((Qp F t).eval y / P.eval y) y := by
    intro y hy
    have hP : HasDerivAt (fun y => P.eval y) ((Polynomial.derivative P).eval y) y :=
      Polynomial.hasDerivAt (p := P) y
    have hP' : HasDerivAt (fun y => P.eval y / ρ) (((Polynomial.derivative P).eval y) / ρ) y :=
      hP.div_const ρ
    have hlog := hP'.log (div_ne_zero hy.ne' hρpos.ne')
    have hL : HasDerivAt (fun y => L.eval y) ((Polynomial.derivative L).eval y) y :=
      Polynomial.hasDerivAt (p := L) y
    have h := hlog.sub hL
    have hQ : (Qp F t).eval y
        = (Polynomial.derivative P).eval y - (Polynomial.derivative L).eval y * P.eval y := by
      rw [show Qp F t = Polynomial.derivative P - Polynomial.derivative L * P from rfl,
        Polynomial.eval_sub, Polynomial.eval_mul]
    have hderiv_eq : ((Polynomial.derivative P).eval y / ρ) / (P.eval y / ρ) -
        (Polynomial.derivative L).eval y = (Qp F t).eval y / P.eval y := by
      rw [hQ]
      field_simp [hρpos.ne', hy.ne']
    exact h.congr_deriv hderiv_eq
  have hbound : ∀ y ∈ Set.Icc (0:ℝ) 1, ρ/2 ≤ P.eval y →
      ‖(Qp F t).eval y / P.eval y‖ ≤ (2*K/ρ) * y^6 := by
    intro y hy hyρ
    have hy0 : 0 ≤ y := hy.1
    have hPpos : 0 < P.eval y := lt_of_lt_of_le (by linarith) hyρ
    have hQeval : (Qp F t).eval y = y^6 * Q'.eval y := by
      rw [hQ']
      simp [Polynomial.eval_mul, Polynomial.eval_pow]
    have hPinv : 1 / P.eval y ≤ 2/ρ := by
      rw [div_le_div_iff₀ hPpos hρpos]
      linarith
    rw [hQeval, Real.norm_eq_abs, abs_div, abs_of_pos hPpos,
      abs_mul, abs_pow, abs_of_nonneg hy0]
    have h1 : y^6 * |Q'.eval y| ≤ y^6 * K :=
      mul_le_mul_of_nonneg_left (hK y hy) (pow_nonneg hy0 6)
    have h3 : 0 ≤ 1 / P.eval y := one_div_nonneg.mpr hPpos.le
    have h4 : 0 ≤ y^6 * K := mul_nonneg (pow_nonneg hy0 6) hK0
    have h5 : y^6 * |Q'.eval y| * (1 / P.eval y) ≤ y^6 * K * (2/ρ) :=
      mul_le_mul h1 hPinv h3 h4
    have h6 : y^6 * |Q'.eval y| / P.eval y = y^6 * |Q'.eval y| * (1 / P.eval y) := by
      rw [div_eq_mul_inv, one_div]
    have h7 : y^6 * K * (2/ρ) = (2*K/ρ) * y^6 := by ring
    linarith [h5, h6, h7]
  refine IsBigO.of_bound (2*K/ρ) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min δ 1 by positivity)] with x hx
  have hxpos : 0 < x := hx.1
  have hxδ : x < δ := hx.2.trans_le (min_le_left _ _)
  have hx1 : x ≤ 1 := hx.2.le.trans (min_le_right _ _)
  have hPpos : ∀ y ∈ Set.Icc (0:ℝ) x, ρ/2 ≤ P.eval y := by
    intro y hy
    have hyδ : y < δ := lt_of_le_of_lt hy.2 hxδ
    have hd : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      exact hyδ
    exact hδ hd
  have hdiff : ∀ y ∈ Set.Icc (0:ℝ) x,
      DifferentiableAt ℝ (fun y => Real.log (P.eval y / ρ) - L.eval y) y := by
    intro y hy
    exact (hderiv y (lt_of_lt_of_le (by linarith) (hPpos y hy))).differentiableAt
  have hbd : ∀ y ∈ Set.Icc (0:ℝ) x,
      ‖deriv (fun y => Real.log (P.eval y / ρ) - L.eval y) y‖ ≤ (2*K/ρ) * x^6 := by
    intro y hy
    have hy1 : y ≤ 1 := hy.2.trans hx1
    have hyI : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1, hy1⟩
    have hyρ : ρ/2 ≤ P.eval y := hPpos y hy
    rw [(hderiv y (lt_of_lt_of_le (by linarith) hyρ)).deriv]
    exact (hbound y hyI hyρ).trans (by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ hy.1 hy.2 6
      · positivity)
  have hmem0 : (0:ℝ) ∈ Set.Icc (0:ℝ) x := ⟨le_refl _, hxpos.le⟩
  have hxmem : x ∈ Set.Icc (0:ℝ) x := ⟨hxpos.le, le_refl _⟩
  have hmvt := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le
    hdiff hbd hmem0 hxmem
  have hGx : Real.log (P.eval x / ρ) - L.eval x =
      Real.log (app F 6 t x / (2/(1+t))) - (Lq t).eval x := by
    simp only [P, L, ρ]
    rw [Pp_eval F t x (fraction_regular S F hS hSq hF hEq t ht)]
  have hG0 : Real.log (P.eval 0 / ρ) - L.eval 0 = 0 := by
    rw [hP0, hL0, sub_zero, div_self hρpos.ne', Real.log_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rw [hG0, hGx] at hmvt
  simp only [sub_zero] at hmvt
  rw [abs_of_pos hxpos] at hmvt
  simp only [Real.norm_eq_abs]
  rw [abs_pow, abs_of_pos hxpos]
  calc
    |Real.log (app F 6 t x / (2/(1+t))) - (Lq t).eval x| ≤ (2*K/ρ) * x^6 * x := hmvt
    _ = (2*K/ρ) * x^7 := by ring

/-- `s^(n+1/2) = (√s)^(2n+1)` for `s > 0`. -/
lemma rpow_sqrt_odd (s : ℝ) (hs : 0 < s) (n : ℕ) :
    s ^ ((n:ℝ) + 1/2) = Real.sqrt s ^ (2*n+1) := by
  rw [Real.rpow_add hs, Real.rpow_natCast, ← Real.sqrt_eq_rpow, pow_succ, pow_mul,
    Real.sq_sqrt hs.le]

/-- C5: the sextic identity. -/
lemma sextic_eq (a x : ℝ) (ha : -1/4 < a) :
    (Lq (Real.sqrt (1+4*a))).eval x = ch07RSextic a x := by
  have hs : 0 < 1 + 4*a := by linarith
  have ht0 : 0 < Real.sqrt (1+4*a) := Real.sqrt_pos.2 hs
  have h5 : Real.rpow (1+4*a) (5/2) = Real.sqrt (1+4*a) ^ 5 := by
    rw [Real.rpow_eq_pow, show (5/2:ℝ) = ((2:ℕ):ℝ) + 1/2 by norm_num,
      rpow_sqrt_odd _ hs]
  have h11 : Real.rpow (1+4*a) (11/2) = Real.sqrt (1+4*a) ^ 11 := by
    rw [Real.rpow_eq_pow, show (11/2:ℝ) = ((5:ℕ):ℝ) + 1/2 by norm_num,
      rpow_sqrt_odd _ hs]
  have h17 : Real.rpow (1+4*a) (17/2) = Real.sqrt (1+4*a) ^ 17 := by
    rw [Real.rpow_eq_pow, show (17/2:ℝ) = ((8:ℕ):ℝ) + 1/2 by norm_num,
      rpow_sqrt_odd _ hs]
  have hsq : 1 + 4*a = Real.sqrt (1+4*a) ^ 2 := (Real.sq_sqrt hs.le).symm
  unfold ch07RSextic ch07RPrefix
  rw [h5, h11, h17]
  generalize Real.sqrt (1+4*a) = t at ht0 hsq ⊢
  rw [hsq]
  have ha' : a = (t^2 - 1)/4 := by linarith
  subst ha'
  have hI : Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) := by decide
  simp only [Lq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hI]
  simp [Finset.sum_insert, cR]
  have ht : t ≠ 0 := ht0.ne'
  field_simp
  ring

end
end RamanujanLostNotebook.PartI.Eq7410


