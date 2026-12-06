-- Prove2me | Definitions.hex_85.hex_b1.Def_RNotes_PartI_Chapter14_Entry_14_4_1
-- name    : RNotes_PartI_Chapter14_Entry_14_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:21:48.211764+00:00
-- url     : https://prove2.me/theorems/85b1d8c6-6a8f-579a-ab0f-509e8782258e
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Entry_14_4_1
-- statement:
--   Support module `RNotes.PartI.Chapter14.Entry_14_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 48 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Entry_14_4_1 of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 14.4.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.4.1.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_4_1` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_4_1

open RNotes RNotes.PartI.Chapter14
open Filter Set MeasureTheory
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)

noncomputable section

private abbrev ER := RNotes.PartI.Chapter02.T1RRAnalytic.E
private abbrev UR := RNotes.PartI.Chapter02.T1RRAnalytic.unit
private abbrev FC := RNotes.PartI.Chapter03.F
private abbrev CC := RNotes.PartI.Chapter03.C
private abbrev fm := RNotes.PartI.Chapter03.fm

private theorem disk (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ‖(t : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] using h1

private theorem pow_disk (t : ℝ) (h0 : 0 < t) (h1 : t < 1)
    (n : ℕ) (hn : n ≠ 0) : t^n < 1 :=
  pow_lt_one₀ h0.le h1 hn

private theorem ER_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < ER t :=
  RNotes.PartI.Chapter02.T1RRAnalytic.E_pos t h0 h1

private theorem ER_cast (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (ER t : ℂ) = fm (t : ℂ) :=
  RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t
    (by simpa [abs_of_pos h0] using h1)

private theorem ER5_cast (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (ER (t^5) : ℂ) = fm ((t : ℂ)^5) := by
  simpa only [Complex.ofReal_pow] using
    ER_cast (t^5) (pow_pos h0 5) (pow_disk t h0 h1 5 (by decide))

private theorem FC_eq_UR (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    FC (t : ℂ) = (UR t : ℂ) := by
  calc
    FC (t : ℂ) = RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (t : ℂ) :=
      RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC (t : ℂ) (disk t h0 h1)
    _ = (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR t : ℂ) :=
      (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast t
        (by simpa [abs_of_pos h0] using h1)).symm
    _ = (UR t : ℂ) := rfl

private theorem R_eq_FC (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    R t = Real.rpow t (1/5) * (FC (t : ℂ)).re := by
  have h := RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC
    (t : ℂ) (disk t h0 h1)
  calc
    R t = Real.rpow t (1/5) *
        (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (t : ℂ)).re := rfl
    _ = _ := congrArg (fun z : ℂ => Real.rpow t (1/5) * z.re) h.symm

private theorem R_eq_old (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    R t = RNotes.PartI.Chapter02.R t := by
  rw [R_eq_FC t h0 h1, FC_eq_UR t h0 h1, Complex.ofReal_re]
  change t^((1:ℝ)/5) * RNotes.PartI.Chapter02.T1RRAnalytic.unit t =
    RNotes.PartI.Chapter02.R t
  exact (RNotes.PartI.Chapter02.T1RRAnalytic.R_product t h0 h1).symm

private theorem R_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < R t := by
  rw [R_eq_old t h0 h1]
  exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos t h0 h1

/-- Real form of the integrand; the coercion to the source complex
integrand is checked separately, including its value at one. -/
private def J (t : ℝ) : ℝ :=
  ER t ^ 5 / (ER (t^5) * t)

private theorem J_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < J t :=
  div_pos (pow_pos (ER_pos t h0 h1) 5)
    (mul_pos (ER_pos (t^5) (pow_pos h0 5)
      (pow_disk t h0 h1 5 (by decide))) h0)

/-! ## Transport the already proved RR differential identity. -/

private theorem FC_hasDerivAt_real (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun x : ℝ => (FC (x : ℂ)).re)
      ((ER t ^ 5 / ER (t^5) - 1) * UR t / (5*t)) t := by
  have ht := disk t h0 h1
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  obtain ⟨c', hc, hc'⟩ :=
    RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4 (t : ℂ) ht
  have hF0 := RNotes.PartI.Chapter03.RRConvergentBridge.F_ne_zero_disk
    (t : ℂ) ht
  have hC0 : CC (t : ℂ) ≠ 0 := by
    change (1 : ℂ) / FC (t : ℂ) ≠ 0
    exact div_ne_zero one_ne_zero hF0
  have hFC (z : ℂ) : FC z = (CC z)⁻¹ := by
    simp only [RNotes.PartI.Chapter03.C, one_div, inv_inv]
  let f' : ℂ := -c' / CC (t : ℂ)^2
  have hd : HasDerivAt FC f' (t : ℂ) := by
    have hh := hc.inv hC0
    have he : FC = (fun z : ℂ => (CC z)⁻¹) := funext hFC
    rw [he]
    exact hh
  have hlog : 5*(t : ℂ)*f' =
      (fm (t : ℂ)^5/fm ((t : ℂ)^5)-1)*FC (t : ℂ) := by
    calc
      _ = -((5*(t : ℂ)*c')/CC (t : ℂ)^2) := by dsimp [f']; ring
      _ = -(((1-fm (t : ℂ)^5/fm ((t : ℂ)^5))*CC (t : ℂ))/
          CC (t : ℂ)^2) := by rw [hc']
      _ = _ := by
        rw [hFC (t : ℂ)]
        field_simp [hC0] <;> ring
  have hcoef : f' =
      (((ER t ^ 5 / ER (t^5)-1)*UR t/(5*t) : ℝ) : ℂ) := by
    push_cast
    rw [ER_cast t h0 h1, ER5_cast t h0 h1, ← FC_eq_UR t h0 h1]
    apply (eq_div_iff (mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) ht0)).2
    linear_combination hlog
  rw [hcoef] at hd
  simpa only [Complex.ofReal_re] using hd.real_of_complex

private theorem R_hasDerivAt (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt R (R t * J t / 5) t := by
  have hu := FC_hasDerivAt_real t h0 h1
  have hr : HasDerivAt (fun x : ℝ => Real.rpow x (1/5))
      (Real.rpow t (1/5)/(5*t)) t := by
    change HasDerivAt (fun x : ℝ => x^((1:ℝ)/5))
      (t^((1:ℝ)/5)/(5*t)) t
    have hh := Real.hasDerivAt_rpow_const (x := t) (p := (1:ℝ)/5)
      (Or.inl h0.ne')
    have he : ((1:ℝ)/5) * t^((1:ℝ)/5-1) =
        t^((1:ℝ)/5)/(5*t) := by
      rw [Real.rpow_sub h0, Real.rpow_one]
      ring
    rw [he] at hh
    exact hh
  have hh := hr.mul hu
  change HasDerivAt
    (fun x : ℝ => Real.rpow x (1/5)*(FC (x : ℂ)).re)
    (Real.rpow t (1/5)/(5*t)*(FC (t : ℂ)).re +
      Real.rpow t (1/5)*((ER t^5/ER (t^5)-1)*UR t/(5*t))) t at hh
  have hcoef :
      Real.rpow t (1/5)/(5*t)*(FC (t : ℂ)).re +
        Real.rpow t (1/5)*((ER t^5/ER (t^5)-1)*UR t/(5*t)) =
        R t * J t / 5 := by
    rw [R_eq_FC t h0 h1, FC_eq_UR t h0 h1, Complex.ofReal_re]
    unfold J
    have he5 := (ER_pos (t^5) (pow_pos h0 5)
      (pow_disk t h0 h1 5 (by decide))).ne'
    field_simp [h0.ne', he5] <;> ring
  rw [hcoef] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) 1 from ⟨h0,h1⟩)]
    with x hx
  exact R_eq_FC x hx.1 hx.2

private theorem logR_hasDerivAt (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun x : ℝ => 5 * Real.log (R x)) (J t) t := by
  have hr := R_hasDerivAt t h0 h1
  have hp := (R_pos t h0 h1).ne'
  have hh := ((Real.hasDerivAt_log hp).comp t hr).const_mul (5:ℝ)
  have hc : 5 * ((R t)⁻¹ * (R t * J t / 5)) = J t := by
    field_simp [hp] <;> ring
  rw [hc] at hh
  simpa only [Function.comp_def] using hh

/-! ## The endpoint via residue products, without eta inversion. -/

/-- A positive Euler-type product is at most its first factor.
Prove this on finite prefixes, then pass to the genuine product limit. -/
private theorem poch_le_first (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    qPochR a b ≤ 1-a := by
  have hfac (k : ℕ) : 0 ≤ 1-a*b^k ∧ 1-a*b^k ≤ 1 := by
    have hpow : b^k ≤ 1 := pow_le_one₀ hb0 hb1.le
    have hab : a*b^k ≤ a :=
      mul_le_of_le_one_right ha0 hpow
    have hn : 0 ≤ a*b^k := mul_nonneg ha0 (pow_nonneg hb0 _)
    constructor <;> linarith
  have hbnd (n : ℕ) :
      (∏ k ∈ Finset.range (n+1), (1-a*b^k)) ≤ 1-a := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        exact (mul_le_of_le_one_right
          (Finset.prod_nonneg (fun k _ => (hfac k).1))
          (hfac (n+1)).2).trans ih
  have hm := qPochR_multipliable a b (by simpa [abs_of_nonneg hb0] using hb1)
  have ht : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1-a*b^k))
      atTop (𝓝 (qPochR a b)) := hm.hasProd.tendsto_prod_nat
  exact le_of_tendsto (ht.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hbnd)

private def residue (t : ℝ) (k : ℕ) : ℝ := qPochR (t^k) (t^5)

private theorem residue_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1)
    (k : ℕ) (hk : k ≠ 0) : 0 < residue t k := by
  unfold residue
  exact qPochR_pos _ _
    (by rw [abs_of_pos (pow_pos h0 _)]; exact pow_disk t h0 h1 k hk)
    (by rw [abs_of_pos (pow_pos h0 _)]; exact pow_disk t h0 h1 5 (by decide))

private theorem residue_le_first (t : ℝ) (h0 : 0 < t) (h1 : t < 1)
    (k : ℕ) (hk : k ≠ 0) : residue t k ≤ 1-t^k :=
  poch_le_first _ _ (pow_nonneg h0.le _) (pow_disk t h0 h1 k hk)
    (pow_nonneg h0.le _) (pow_disk t h0 h1 5 (by decide))

private theorem residue_cast (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (k : ℕ) :
    (residue t k : ℂ) =
      qPochhammerInfinity ((t : ℂ)^k) ((t : ℂ)^5) := by
  change (qPochR (t^k) (t^(5:ℕ)) : ℂ) =
    qPochhammerInfinity ((t : ℂ)^k) ((t : ℂ)^(5:ℕ))
  have hk : ((t^k : ℝ) : ℂ) = (t : ℂ)^k := by
    exact Complex.ofReal_pow t k
  have h5 : ((t^(5:ℕ) : ℝ) : ℂ) = (t : ℂ)^(5:ℕ) := by
    exact Complex.ofReal_pow t 5
  calc
    _ = qPochhammerInfinity ((t^k : ℝ) : ℂ) ((t^(5:ℕ) : ℝ) : ℂ) :=
      RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast (t^k) (t^(5:ℕ))
        (by rw [abs_of_pos (pow_pos h0 _)]; exact pow_disk t h0 h1 5 (by decide))
    _ = _ := congrArg₂ qPochhammerInfinity hk h5

private theorem ER_dissection (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ER t = residue t 1 * residue t 2 * residue t 3 * residue t 4 * ER (t^5) := by
  have hc := RNotes.Upstream.qPochhammerInfinity_self_eq_modFiveProducts
    (t : ℂ) (disk t h0 h1)
  simp only [RNotes.Upstream.modFiveProduct_eq_qPochhammer] at hc
  change fm (t : ℂ) = _ at hc
  rw [← ER_cast t h0 h1, ← residue_cast t h0 h1 1,
    ← residue_cast t h0 h1 2, ← residue_cast t h0 h1 3,
    ← residue_cast t h0 h1 4] at hc
  change (ER t : ℂ) = _ * fm ((t : ℂ)^5) at hc
  rw [← ER5_cast t h0 h1] at hc
  exact_mod_cast hc

private theorem ER_ratio_bound (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < ER t / ER (t^5) ∧ ER t / ER (t^5) ≤ 1-t := by
  have he := ER_pos (t^5) (pow_pos h0 5) (pow_disk t h0 h1 5 (by decide))
  have hp (k : ℕ) (hk : k ≠ 0) := residue_pos t h0 h1 k hk
  have hb (k : ℕ) (hk : k ≠ 0) : residue t k ≤ 1 := by
    have h := residue_le_first t h0 h1 k hk
    linarith [pow_nonneg h0.le k]
  have hmul : ER t / ER (t^5) =
      residue t 1 * residue t 2 * residue t 3 * residue t 4 := by
    apply (div_eq_iff he.ne').2
    exact ER_dissection t h0 h1
  refine ⟨div_pos (ER_pos t h0 h1) he, ?_⟩
  rw [hmul]
  calc
    _ ≤ residue t 1 * residue t 2 * residue t 3 :=
      mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (hp 1 (by decide)).le (hp 2 (by decide)).le)
          (hp 3 (by decide)).le) (hb 4 (by decide))
    _ ≤ residue t 1 * residue t 2 :=
      mul_le_of_le_one_right
        (mul_nonneg (hp 1 (by decide)).le (hp 2 (by decide)).le)
        (hb 3 (by decide))
    _ ≤ residue t 1 :=
      mul_le_of_le_one_right (hp 1 (by decide)).le (hb 2 (by decide))
    _ ≤ 1-t := by
      simpa only [pow_one] using residue_le_first t h0 h1 1 (by decide)

/-- Extend only the defect, not the original continued fraction,
at the endpoint of integration. -/
private def D (t : ℝ) : ℝ :=
  if t < 1 then (ER t / ER (t^5))^6/t else 0

private theorem D_bound (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) :
    0 ≤ D t ∧ D t ≤ (1-t)^6/t := by
  by_cases ht : t < 1
  · have hh := ER_ratio_bound t h0 ht
    rw [D, if_pos ht]
    exact ⟨div_nonneg (pow_nonneg hh.1.le _) h0.le,
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hh.1.le hh.2 6) h0.le⟩
  · have he : t = 1 := le_antisymm h1 (le_of_not_gt ht)
    subst t
    norm_num [D]

private def rad (d : ℝ) : ℝ :=
  Real.sqrt (((11+d)/2)^2+1) - (11+d)/2

private theorem rad_eq (x d : ℝ) (hx : 0 < x) (hd : 0 ≤ d)
    (h : 1/x-x-11=d) : rad d = x := by
  have he : x^2+(11+d)*x=1 := by
    have hh : (1/x-x-11)*x=d*x := congrArg (fun y : ℝ => y*x) h
    field_simp [hx.ne'] at hh
    nlinarith only [hh]
  have hsq : (x+(11+d)/2)^2 = ((11+d)/2)^2+1 := by
    nlinarith only [he]
  have hsum : 0 ≤ x+(11+d)/2 := by linarith
  unfold rad
  rw [← hsq, Real.sqrt_sq hsum]
  ring

private theorem rad_D_eq (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    rad (D t) = R t ^ 5 := by
  have h := RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real t h0 h1
  rw [← R_eq_old t h0 h1] at h
  have hd : D t = ER t^6/(t*ER (t^5)^6) := by
    rw [D, if_pos h1, div_pow]
    ring
  apply rad_eq _ _ (pow_pos (R_pos t h0 h1) 5)
    (D_bound t h0 h1.le).1
  rw [hd]
  exact h

private def gold : ℝ := (Real.sqrt 5-1)/2

private theorem gold_pos : 0 < gold := by
  have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg 5
  unfold gold
  nlinarith

private theorem rad_zero : rad 0 = gold^5 := by
  have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hg : gold^2+gold=1 := by
    unfold gold
    nlinarith only [hs]
  have hg5 : gold^5 = 5*gold-3 := by
    linear_combination (gold^3-gold^2+2*gold-3)*hg
  have he : ((5*Real.sqrt 5)/2)^2 = ((11+(0:ℝ))/2)^2+1 := by
    nlinarith only [hs]
  unfold rad
  rw [← he, Real.sqrt_sq (by positivity : 0 ≤ (5*Real.sqrt 5)/2), hg5]
  unfold gold
  ring

private def H (t : ℝ) : ℝ := Real.log (rad (D t))

private theorem H_eq (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    H t = 5 * Real.log (R t) := by
  rw [H, rad_D_eq t h0 h1, Real.log_pow]
  norm_num

private theorem H_one : H 1 = 5 * Real.log gold := by
  rw [H, show D 1 = 0 by norm_num [D], rad_zero, Real.log_pow]
  norm_num

private theorem H_hasDerivAt (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt H (J t) t := by
  apply (logR_hasDerivAt t h0 h1).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) 1 from ⟨h0,h1⟩)]
    with x hx
  exact H_eq x hx.1 hx.2

/-- The endpoint limit is established within the very interval of
integration. No assertion of continuity of the original R at 1 is used. -/
private theorem D_tendsto_one (q : ℝ) (hq0 : 0 < q) :
    Tendsto D (𝓝[Icc q 1] 1) (𝓝 0) := by
  have hb : ∀ᶠ t in 𝓝[Icc q 1] (1:ℝ), 0 ≤ D t ∧ D t ≤ (1-t)^6/t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact D_bound t (hq0.trans_le ht.1) ht.2
  have hc : ContinuousAt (fun t : ℝ => (1-t)^6/t) 1 :=
    ((continuousAt_const.sub continuousAt_id).pow 6).div continuousAt_id (by norm_num)
  have hu : Tendsto (fun t : ℝ => (1-t)^6/t) (𝓝[Icc q 1] 1) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => (1-t)^6/t)
        (𝓝[Icc q 1] 1) (𝓝 ((1-(1:ℝ))^6/1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))

private theorem H_continuousOn (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousOn H (Icc q 1) := by
  intro t ht
  by_cases he : t = 1
  · subst t
    have hc : Continuous rad := by
      unfold rad
      fun_prop
    have hl : ContinuousAt Real.log (rad 0) := by
      apply Real.continuousAt_log
      rw [rad_zero]
      exact pow_ne_zero _ gold_pos.ne'
    have hD := D_tendsto_one q hq0
    have hrad : Tendsto (fun t => rad (D t)) (𝓝[Icc q 1] 1) (𝓝 (rad 0)) :=
      hc.continuousAt.tendsto.comp hD
    change Tendsto H (𝓝[Icc q 1] 1) (𝓝 (H 1))
    have htend := hl.tendsto.comp hrad
    have hD1 : D 1 = 0 := by norm_num [D]
    first | (have hsimpa_aux := htend; simp only [Function.comp_def, H, hD1] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := htend; simp only [Function.comp_def, H, hD1] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact htend
          | (delta Function.comp_def; simpa only [Function.comp_def, H, hD1] using htend)
          | (delta H; simpa only [Function.comp_def, H, hD1] using htend)
          | (delta hD1; simpa only [Function.comp_def, H, hD1] using htend)
          | simpa only [Function.comp_def, H, hD1] using htend
  · have ht1 : t < 1 := lt_of_le_of_ne ht.2 he
    exact (H_hasDerivAt t (hq0.trans_le ht.1) ht1).continuousAt.continuousWithinAt

/-! ## Integrability, FTC, and the exact complex source statement. -/

private theorem interval_J (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable J volume q 1 ∧
      (∫ t in q..1, J t) = 5*Real.log gold-5*Real.log (R q) := by
  have hc := H_continuousOn q hq0 hq1
  have hd : ∀ t ∈ Ioo q 1, HasDerivAt H (J t) t :=
    fun t ht => H_hasDerivAt t (hq0.trans ht.1) ht.2
  have hp : ∀ t ∈ Ioo q 1, 0 ≤ J t :=
    fun t ht => (J_pos t (hq0.trans ht.1) ht.2).le
  have hi : IntervalIntegrable J volume q 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le hq1.le] using hc
    · simpa only [min_eq_left hq1.le, max_eq_right hq1.le] using hd
    · simpa only [min_eq_left hq1.le, max_eq_right hq1.le] using hp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hq1.le hc hd hi
  rw [H_one, H_eq q hq0 hq1] at he
  exact ⟨hi, he⟩

private theorem fMinus_one : fMinus 1 = 0 := by
  unfold fMinus qPochhammerInfinity
  apply tprod_of_exists_eq_zero
  exact ⟨0, by simp [qPochhammerFactor]⟩

private theorem ER_one : ER 1 = 0 := by
  change qPochR (1 : ℝ) 1 = 0
  unfold qPochR
  apply tprod_of_exists_eq_zero
  exact ⟨0, by norm_num⟩

private theorem J_cast_on (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℝ) (ht : t ∈ Icc q 1) :
    (J t : ℂ) = fMinus (t : ℂ)^5 /
      (fMinus ((t : ℂ)^5)*(t : ℂ)) := by
  by_cases he : t = 1
  · subst t
    simp [J, ER_one, fMinus_one]
  · have h0 : 0 < t := hq0.trans_le ht.1
    have h1 : t < 1 := lt_of_le_of_ne ht.2 he
    unfold J
    push_cast
    rw [ER_cast t h0 h1, ER5_cast t h0 h1]
    rfl

private theorem integral_cast (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hi : IntervalIntegrable J volume q 1) :
    (∫ t in q..1, fMinus t^5/(fMinus (t^5)*t)) =
      ((∫ t in q..1, J t : ℝ) : ℂ) := by
  calc
    _ = ∫ t in q..1, (J t : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc q 1 := by
        simpa only [uIcc_of_le hq1.le] using ht
      exact (J_cast_on q hq0 hq1 t ht').symm
    _ = _ := by
      exact Complex.ofRealCLM.intervalIntegral_comp_comm hi

private theorem real_conclusion (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R q = gold * Real.exp (-(1/5:ℝ)*(∫ t in q..1, J t)) := by
  obtain ⟨_, hI⟩ := interval_J q hq0 hq1
  have hp := R_pos q hq0 hq1
  rw [hI, show -(1/5:ℝ)*(5*Real.log gold-5*Real.log (R q)) =
    Real.log (R q)-Real.log gold by ring,
    Real.exp_sub, Real.exp_log hp, Real.exp_log gold_pos]
  field_simp [gold_pos.ne'] <;> ring

/-- Entry 14.4.1: `entry_14_4_1` holds for all parameters. -/
theorem entry_14_4_1 (q : ℝ) : RNotes.PartI.Chapter14.entry_14_4_1 q := by
  unfold RNotes.PartI.Chapter14.entry_14_4_1
  intro hq
  obtain ⟨hq0,hq1⟩ := hq
  have hi := (interval_J q hq0 hq1).1
  rw [integral_cast q hq0 hq1 hi]
  change (R q : ℂ) = (gold : ℂ) *
    Complex.exp (-((1/5:ℝ):ℂ) * ((∫ t in q..1, J t : ℝ):ℂ))
  have h := congrArg (fun x : ℝ => (x : ℂ)) (real_conclusion q hq0 hq1)
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp] using h

/-- The real open-interval formulation of the endpoint integral, with
integrability certified by the same FTC argument as the source entry. -/
theorem real_open_conclusion (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntegrableOn (fun t : ℝ => (fMinus (t : ℂ)).re ^ 5 /
      ((fMinus ((t : ℂ) ^ 5)).re * t)) (Ioo q 1) ∧
    R q = (Real.sqrt 5 - 1) / 2 *
      Real.exp (-(1 / 5 : ℝ) * ∫ t in Ioo q 1,
        (fMinus (t : ℂ)).re ^ 5 / ((fMinus ((t : ℂ) ^ 5)).re * t)) := by
  let K : ℝ → ℝ := fun t => (fMinus (t : ℂ)).re ^ 5 /
    ((fMinus ((t : ℂ) ^ 5)).re * t)
  change IntegrableOn K (Ioo q 1) ∧
    R q = gold * Real.exp (-(1 / 5 : ℝ) * ∫ t in Ioo q 1, K t)
  have heq : Set.EqOn J K (Ioo q 1) := by
    intro t ht
    have ht0 : 0 < t := hq0.trans ht.1
    have hA := congrArg Complex.re (ER_cast t ht0 ht.2)
    have hB := congrArg Complex.re (ER5_cast t ht0 ht.2)
    simp only [Complex.ofReal_re] at hA hB
    change ER t = (fMinus (t : ℂ)).re at hA
    change ER (t ^ 5) = (fMinus ((t : ℂ) ^ 5)).re at hB
    change ER t ^ 5 / (ER (t ^ 5) * t) =
      (fMinus (t : ℂ)).re ^ 5 / ((fMinus ((t : ℂ) ^ 5)).re * t)
    rw [hA, hB]
  have hi : IntegrableOn J (Ioo q 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hq1.le).1
      (interval_J q hq0 hq1).1
  refine ⟨hi.congr_fun heq measurableSet_Ioo, ?_⟩
  have hInt : (∫ t in q..1, J t) = ∫ t in Ioo q 1, K t := by
    rw [intervalIntegral.integral_of_le hq1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo heq
  rw [← hInt]
  exact real_conclusion q hq0 hq1

end

end RNotes.PartI.Chapter14.Entry_14_4_1


