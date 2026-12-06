-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_6_1_b_complex
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:18:15.615843+00:00
-- url     : https://prove2.me/submissions/dba05fa7-495b-4f9f-8e9d-57c70ae4d77b

import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_c2.hex_a5.Def_RNotes_PartI_Chapter02_Entry_2_6_1
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_6_1_b_complex`

Title: Complex squared relation for R(q^2).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.1, p. 80, eq. (2.6.8).
Follows from: no rnote theorem states this. Nearest rnote material (real `0 < q < 1` only): `RNotes.PartI.Chapter02.T2Analytic.first_power`, `RNotes.PartI.Chapter02.T2Algebra.quartic_of_eta`, `T2Algebra.select_root`, and `RNotes.PartI.Chapter02.Entry_2_6_1` for `t2`; statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: the node is a complex-variable identity (`z : ℂ`, `z.re < 0`, `q = Complex.exp z`, fifth root `Complex.exp (z / 5)`, R as `ch02R q r = r * rrH q / rrG q`); rnote Chapter 2 works only with real `0 < q < 1`. No rnote theorem states this complex identity, so the node does not follow from rnote as is.
Difference: the identity is the squared, branch-free form `(2t^2(1/R2 - R2) - (1 - 2t + t^3))^2 = 1 - 4t - 10t^3 - 4t^5 + t^6` with `R2 = ch02R (q ^ 2) (r ^ 2)`; no rnote statement of this form even for real q.
Difference: extra conjuncts `rrG (exp z ^ 2) ≠ 0`, `thetaChi (-exp (5z)) ≠ 0`, `R2 ≠ 0`, `t ≠ 0`.
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_6_1` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02 (R qPochR)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open scoped Topology BigOperators

private theorem p262b_poch (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer, RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ k ∈ Finset.range (n + 1), (1 - q * q ^ k)) =
        RNotes.Upstream.finiteQPochhammer q n * (1 - q ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch q q n * (1 - q * q ^ n) = _
      rw [ih, pow_succ, mul_comm (q ^ n) q]

private theorem p262b_G (q : ℂ) : rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [p262b_poch, pow_two]

private theorem p262b_H (q : ℂ) : rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [p262b_poch, show n ^ 2 + n = n * (n + 1) by ring]

private theorem p262b_chi (r : ℂ) : thetaChi (-r) = movingProduct 1 2 r := by
  unfold thetaChi movingProduct qPochInf RNotes.qPochhammerInfinity
    RNotes.qPochhammerFactor
  simp only [neg_neg, neg_sq, pow_one]

private theorem p262b_chi25 (r : ℂ) :
    thetaChi (-(r^25)) = movingProduct 25 50 r := by
  rw [p262b_chi]
  unfold movingProduct
  rw [pow_one, ← pow_mul]

private noncomputable def p262bC (r : ℂ) : ℂ :=
  movingProduct 1 2 r / movingProduct 25 50 r

private noncomputable def p262bU (r : ℂ) : ℂ :=
  (movingProduct 10 50 r * movingProduct 40 50 r) /
    (movingProduct 20 50 r * movingProduct 30 50 r)

private noncomputable def p262bT (r : ℂ) : ℂ := r * p262bC r

private theorem p262bU_eq (r : ℂ) :
    p262bU r = RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC ((r^5)^2) := by
  unfold p262bU RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC movingProduct
  simp only [← pow_mul]

private theorem p262bC_ne (r : ℂ) (hr : ‖r‖ < 1) : p262bC r ≠ 0 :=
  div_ne_zero (movingProduct_ne_zero 1 2 (by decide) (by decide) hr)
    (movingProduct_ne_zero 25 50 (by decide) (by decide) hr)

private theorem p262bU_ne (r : ℂ) (hr : ‖r‖ < 1) : p262bU r ≠ 0 := by
  unfold p262bU
  exact div_ne_zero
    (mul_ne_zero (movingProduct_ne_zero 10 50 (by decide) (by decide) hr)
      (movingProduct_ne_zero 40 50 (by decide) (by decide) hr))
    (mul_ne_zero (movingProduct_ne_zero 20 50 (by decide) (by decide) hr)
      (movingProduct_ne_zero 30 50 (by decide) (by decide) hr))

/-- The pole at zero is removed before applying the identity principle. -/
private noncomputable def p262bF (r : ℂ) : ℂ :=
  (2 * p262bC r ^ 2 * (1 / p262bU r - r^4 * p262bU r) -
      (1 - 2 * p262bT r + p262bT r^3))^2 -
    (1 - 4 * p262bT r - 10 * p262bT r^3 - 4 * p262bT r^5 + p262bT r^6)

private theorem p262b_cancel (r : ℂ) (hr : r ≠ 0) (hu : p262bU r ≠ 0) :
    2 * p262bT r ^ 2 * (1 / (r^2 * p262bU r) - r^2 * p262bU r) =
      2 * p262bC r ^ 2 * (1 / p262bU r - r^4 * p262bU r) := by
  unfold p262bT
  field_simp [hr, hu] <;> ring

private theorem p262bF_analytic :
    AnalyticOnNhd ℂ p262bF (Metric.ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hn : ‖r‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hr
  have hprod (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      DifferentiableAt ℂ (movingProduct a b) r :=
    differentiableAt_movingProduct a b ha hb hn
  have hC : DifferentiableAt ℂ p262bC r := by
    unfold p262bC
    exact (hprod 1 2 (by decide) (by decide)).div
      (hprod 25 50 (by decide) (by decide))
      (movingProduct_ne_zero 25 50 (by decide) (by decide) hn)
  have hU : DifferentiableAt ℂ p262bU r := by
    unfold p262bU
    exact ((hprod 10 50 (by decide) (by decide)).mul
      (hprod 40 50 (by decide) (by decide))).div
      ((hprod 20 50 (by decide) (by decide)).mul
        (hprod 30 50 (by decide) (by decide)))
      (mul_ne_zero (movingProduct_ne_zero 20 50 (by decide) (by decide) hn)
        (movingProduct_ne_zero 30 50 (by decide) (by decide) hn))
  have hU0 := p262bU_ne r hn
  have hT : DifferentiableAt ℂ p262bT r := differentiableAt_id.mul hC
  have hd : DifferentiableAt ℂ p262bF r := by
    unfold p262bF
    have hi : DifferentiableAt ℂ (fun w => 1 / p262bU w) r :=
      (differentiableAt_const (c := (1 : ℂ))).div hU hU0
    have hpow : DifferentiableAt ℂ (fun w : ℂ => w^4 * p262bU w) r :=
      (differentiableAt_id.pow 4).mul hU
    have hL := ((hC.pow 2).const_mul (2 : ℂ)).mul (hi.sub hpow)
    have hA := ((differentiableAt_const (c := (1 : ℂ))).sub
      (hT.const_mul (2 : ℂ))).add (hT.pow 3)
    have hD := ((((differentiableAt_const (c := (1 : ℂ))).sub
      (hT.const_mul (4 : ℂ))).sub ((hT.pow 3).const_mul (10 : ℂ))).sub
      ((hT.pow 5).const_mul (4 : ℂ))).add (hT.pow 6)
    exact ((hL.sub hA).pow 2).sub hD
  exact hd.differentiableWithinAt

open RNotes.PartI.Chapter02 in
private theorem p262b_real_squared (x : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hcut : x ≤ T2Analytic.r0) :
    let t := T2Analytic.tR x
    let v := R ((x^5)^2)
    (2*t^2*(1/v-v)-(1-2*t+t^3))^2 =
      1-4*t-10*t^3-4*t^5+t^6 := by
  dsimp only
  let t := T2Analytic.tR x
  let p := T2Analytic.P x
  let p2 := T2Analytic.P (x^2)
  let s := p*t
  let u := R (x^5)
  let v := R ((x^5)^2)
  have hx2 := T2Analytic.pow_lt x hx hx1 2 (by decide)
  have hx5 := T2Analytic.pow_lt x hx hx1 5 (by decide)
  have hx50 : 0 < x^5 := pow_pos hx _
  have ht : 0<t := T2Analytic.tR_pos x hx hx1
  have htb : t≤1/3 := T2Analytic.tR_le_third x hx hx1
  have hp : 0<p := T2Analytic.P_pos x hx hx1
  have hp2 : 0<p2 := T2Analytic.P_pos _ (pow_pos hx _) hx2
  have hs : 0<s := mul_pos hp ht
  have htPQ : t=p/p2 := T2Analytic.tR_eq_PQ x hx hx1
  have htp : t*p2=p := (eq_div_iff hp2.ne').mp htPQ
  have hP : p=s/t := by dsimp [s]; field_simp [ht.ne']
  have hQ : p2=s/t^2 := by
    apply (eq_div_iff (pow_ne_zero _ ht.ne')).2
    dsimp [s]
    linear_combination t*htp
  have hu : 0<u := T2Analytic.R_pos _ hx50 hx5
  have hv : 0<v := T2Analytic.R_pos _ (pow_pos hx50 _)
    (T2Analytic.pow_lt _ hx50 hx5 2 (by decide))
  have hPu : p=1/u-1-u := T2Analytic.first_power x hx hx1
  have hPv : p2=1/v-1-v := by
    have h := T2Analytic.first_power (x^2) (pow_pos hx _) hx2
    rw [show (x^2)^5=(x^5)^2 by ring] at h
    exact h
  have hPQ : 5≤p*p2 := T2Analytic.PQ_ge_cutoff x hx hx1 hcut
  have hden : v+u^2≠0 := by positivity
  have hdeg := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a
    (x^5) hx50 hx5
  change (v-u^2)/(v+u^2)=u*v^2 at hdeg
  have hcross := (div_eq_iff hden).mp hdeg
  have hc : T2Algebra.cross u v=0 := by
    unfold T2Algebra.cross
    linear_combination hcross
  have hM := T2Algebra.etaPoly_of_cross u v p p2 hu hv hPu hPv hc
  obtain ⟨hd,_,hi⟩ := T2Algebra.inverse_data t s p p2 u v
    ht htb hs hP hQ hPu hPv hM hPQ
  have hEq : 2*t^2*(1/v-v)-(1-2*t+t^3)=Real.sqrt (T2Algebra.D t) := by
    have hh := (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0)
      (pow_ne_zero 2 ht.ne'))).mp hi
    linear_combination hh
  change (2*t^2*(1/v-v)-(1-2*t+t^3))^2 = _
  rw [hEq]
  exact Real.sq_sqrt hd

private theorem p262b_cast_moving (x : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (a b : ℕ) (hb : b ≠ 0) :
    (qPochR (x^a) (x^b) : ℂ) = movingProduct a b (x : ℂ) := by
  have h := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast
    (x^a) (x^b) (RNotes.PartI.Chapter02.T2Analytic.abs_pow_lt x hx hx1 b hb)
  push_cast at h
  exact h

open RNotes.PartI.Chapter02 in
private theorem p262bF_real (x : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hcut : x ≤ T2Analytic.r0) : p262bF (x : ℂ) = 0 := by
  have hx5 : x^5 < 1 := T2Analytic.pow_lt x hx hx1 5 (by decide)
  have hx50 : 0 < x^5 := pow_pos hx _
  have hnorm : ‖(x:ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] using hx1
  have hxC0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hx520 : 0 < (x^5)^2 := pow_pos hx50 _
  have hx52 : (x^5)^2 < 1 := T2Analytic.pow_lt _ hx50 hx5 2 (by decide)
  have hU : (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR ((x^5)^2) : ℂ) =
      p262bU (x:ℂ) := by
    rw [p262bU_eq]
    have h := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast ((x^5)^2)
      (by simpa only [abs_of_pos hx520] using hx52)
    push_cast at h
    exact h
  have hroot : ((x^5)^2)^((1:ℝ)/5)=x^2 := by
    rw [show (x^5)^2=(x^2)^5 by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (pow_nonneg hx.le 2)]
    norm_num
  have hR : (R ((x^5)^2) : ℂ) = (x:ℂ)^2 * p262bU (x:ℂ) := by
    rw [RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit _ hx520 hx52, hroot,
      Complex.ofReal_mul, Complex.ofReal_pow, hU]
  have hc1 := p262b_cast_moving x hx hx1 1 2 (by decide)
  have hc25 := p262b_cast_moving x hx hx1 25 50 (by decide)
  have hT : (T2Analytic.tR x : ℂ) = p262bT (x:ℂ) := by
    unfold T2Analytic.tR T2Analytic.ratio T2Analytic.poch p262bT p262bC
    rw [show (x^25)^2=x^50 by ring]
    simp only [pow_one] at hc1 ⊢
    rw [Complex.ofReal_mul, Complex.ofReal_div, hc1, hc25]
  have hre := p262b_real_squared x hx hx1 hcut
  dsimp only at hre
  have hc : (2 * (T2Analytic.tR x : ℂ)^2 *
      (1/(R ((x^5)^2):ℂ)-(R ((x^5)^2):ℂ)) -
      (1-2*(T2Analytic.tR x:ℂ)+(T2Analytic.tR x:ℂ)^3))^2 =
      1-4*(T2Analytic.tR x:ℂ)-10*(T2Analytic.tR x:ℂ)^3-
        4*(T2Analytic.tR x:ℂ)^5+(T2Analytic.tR x:ℂ)^6 := by
    exact_mod_cast hre
  rw [hT, hR, p262b_cancel (x:ℂ) hxC0 (p262bU_ne _ hnorm)] at hc
  unfold p262bF
  exact sub_eq_zero.mpr hc

open RNotes.PartI.Chapter02 in
private theorem p262bF_zero (r : ℂ) (hr : ‖r‖ < 1) : p262bF r = 0 := by
  have hcl : (0:ℂ) ∈ closure ({w : ℂ | p262bF w = (fun _ : ℂ => (0:ℂ)) w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := min (ε/2) (T2Analytic.r0/2)
    have hx : 0<x := lt_min (by positivity) (by linarith [T2Analytic.r0_pos])
    have hxcut : x ≤ T2Analytic.r0 :=
      (min_le_right _ _).trans (by linarith [T2Analytic.r0_pos])
    have hx1 : x < 1 := hxcut.trans_lt T2Analytic.r0_lt_one
    have hxε : x < ε := (min_le_left _ _).trans_lt (by linarith)
    have hxC0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    refine ⟨(x:ℂ), ⟨p262bF_real x hx hx1 hxcut, ?_⟩, ?_⟩
    · simpa only [Set.mem_singleton_iff] using hxC0
    · rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      exact hxε
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) (Metric.ball (0:ℂ) 1) :=
    fun _ _ => analyticAt_const
  have he := p262bF_analytic.eqOn_of_preconnected_of_mem_closure hzero
    (convex_ball (0:ℂ) 1).isPreconnected (Metric.mem_ball_self (by norm_num)) hcl
  exact he (by simpa only [Metric.mem_ball, dist_zero_right] using hr)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (R qPochR)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open scoped Topology BigOperators
open RNotes.PartI.Chapter02 in
open RNotes.PartI.Chapter02 in
open RNotes.PartI.Chapter02 in
theorem solution (z : ℂ) (hz : z.re < 0) :
    rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
    thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
    let q := Complex.exp z
    let r := Complex.exp (z / 5)
    let t := ch02T2 z
    let Rq2 := ch02R (q ^ 2) (r ^ 2)
    Rq2 ≠ 0 ∧ t ≠ 0 ∧
      (2 * t ^ 2 * (1 / Rq2 - Rq2) - (1 - 2 * t + t ^ 3)) ^ 2 =
        1 - 4 * t - 10 * t ^ 3 - 4 * t ^ 5 + t ^ 6 := by
  let r : ℂ := Complex.exp (z/5)
  let q : ℂ := Complex.exp z
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hr : ‖r‖ < 1 := by
    dsimp only [r]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have he : (z/5).re = z.re/5 := by
      norm_num [Complex.div_re] <;> ring
    rw [he]
    linarith
  have hq5 : r^5 = q := by
    dsimp only [r,q]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have hq : ‖q‖ < 1 := by
    rw [← hq5, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  have hq25 : r^25 = Complex.exp (5*z) := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hG : rrG (q^2) ≠ 0 := by
    rw [p262b_G]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk (q^2) hq2
  have hchi : thetaChi (-Complex.exp (5*z)) ≠ 0 := by
    rw [← hq25, p262b_chi25]
    exact movingProduct_ne_zero 25 50 (by decide) (by decide) hr
  have hR : ch02R (q^2) (r^2) = r^2 * p262bU r := by
    unfold ch02R
    rw [p262b_H, p262b_G, mul_div_assoc,
      RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC (q^2) hq2,
      ← hq5, ← p262bU_eq]
  have ht : ch02T2 z = p262bT r := by
    unfold ch02T2 p262bT p262bC
    change r * thetaChi (-r) / thetaChi (-Complex.exp (5*z)) = _
    rw [p262b_chi, ← hq25, p262b_chi25, mul_div_assoc]
  have hu0 := p262bU_ne r hr
  refine ⟨hG, hchi, ?_⟩
  dsimp only
  change ch02R (q^2) (r^2) ≠ 0 ∧ ch02T2 z ≠ 0 ∧
      (2 * ch02T2 z ^ 2 * (1 / ch02R (q^2) (r^2) - ch02R (q^2) (r^2)) -
        (1 - 2 * ch02T2 z + ch02T2 z ^ 3)) ^ 2 =
        1 - 4 * ch02T2 z - 10 * ch02T2 z ^ 3 - 4 * ch02T2 z ^ 5 + ch02T2 z ^ 6
  rw [hR, ht]
  refine ⟨mul_ne_zero (pow_ne_zero 2 hr0) hu0, mul_ne_zero hr0 (p262bC_ne r hr), ?_⟩
  rw [p262b_cancel r hr0 hu0]
  exact sub_eq_zero.mp (p262bF_zero r hr)
