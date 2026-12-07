-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:14:16.217806+00:00
-- url     : https://prove2.me/submissions/b76c1329-b396-4813-bb87-1d17a66598d1

import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3f.hex_a9.Def_RNotes_PartI_Chapter17_Entry_17_2_3
import Mathlib
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_3`

Title: Eta quotient identity at n=4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.3, p. 375, eq. (17.2.2).
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_2_3.entry_17_2_3` (module `RNotes.PartI.Chapter17.Entry_17_2_3`), which proves statement `RNotes.PartI.Chapter17.e17203` of `RNotes.PartI.Chapter17.Statements` for all real parameters. Here u = set1u q and v = set1v q 4.
Difference: variable and domain. The node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only, i.e. real negative w = Real.log q. The node for non-real w needs an extra analytic-continuation step (both sides holomorphic in w on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions. ch17EtaQuotient w a b c = eulerF (exp (a w)) / (exp (c w) * eulerF (exp (b w))) with complex eulerF q = qPochInf q q; rnote uses f q = (qPochhammerInfinity q q).re and real rpow q ^ c. For real w = Real.log q these are the same Euler product (real-valued at real arguments) and exp (c w) = q ^ c, so u and v are the complex casts of rnote's real u and v (unchecked in Lean).
Difference: extra hypothesis hden (u/v + v/u ≠ 0) in the node; rnote has none (for real q the values u, v are positive, so the denominator is automatically nonzero).
Difference: none in the equation itself (same polynomial identity in u and v).
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open Set
open RNotes.PartI.Chapter17 (f rp set1u set1v)

private theorem entry17203_euler_prod (z : ℂ) :
    eulerF z = ∏' n : ℕ, (1 - z ^ (n + 1)) := by
  unfold eulerF qPochInf
  apply tprod_congr
  intro n
  rw [pow_succ']

private theorem entry17203_euler_ne (z : ℂ) (hz : ‖z‖ < 1) :
    eulerF z ≠ 0 := by
  change RNotes.qPochhammerInfinity z z ≠ 0
  exact RNotes.eulerPochhammerInfinity_ne_zero z hz

private theorem entry17203_euler_diff (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ eulerF z := by
  have he : eulerF = (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) :=
    funext entry17203_euler_prod
  have hb : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  rw [he]
  exact ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
    (Metric.isOpen_ball.mem_nhds hb)

private theorem entry17203_exp_norm (a : ℝ) (ha : 0 < a)
    (w : ℂ) (hw : w.re < 0) :
    ‖Complex.exp ((a : ℂ) * w)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using mul_neg_of_pos_of_neg ha hw

private theorem entry17203_quot_ne (w : ℂ) (hw : w.re < 0)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ch17EtaQuotient w a b c ≠ 0 := by
  unfold ch17EtaQuotient
  exact div_ne_zero
    (entry17203_euler_ne _ (entry17203_exp_norm a ha w hw))
    (mul_ne_zero (Complex.exp_ne_zero _)
      (entry17203_euler_ne _ (entry17203_exp_norm b hb w hw)))

private theorem entry17203_quot_diff (w : ℂ) (hw : w.re < 0)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    DifferentiableAt ℂ (fun z => ch17EtaQuotient z a b c) w := by
  have hA : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((a : ℂ) * z)) w := by
    fun_prop
  have hB : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((b : ℂ) * z)) w := by
    fun_prop
  have hC : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((c : ℂ) * z)) w := by
    fun_prop
  have h1 := (entry17203_euler_diff _ (entry17203_exp_norm a ha w hw)).comp w hA
  have h2 := (entry17203_euler_diff _ (entry17203_exp_norm b hb w hw)).comp w hB
  have hn : Complex.exp ((c : ℂ) * w) *
      eulerF (Complex.exp ((b : ℂ) * w)) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _)
      (entry17203_euler_ne _ (entry17203_exp_norm b hb w hw))
  exact h1.div (hC.mul h2) hn

private theorem entry17203_f_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    f q = RNotes.PartI.Chapter02.T1RRAnalytic.E q := by
  have h := RNotes.PartI.Chapter02.T1RRAnalytic.E_cast q hq0 hq1
  simpa only [f, RNotes.eulerFunction, Complex.ofReal_re] using
    (congrArg Complex.re h).symm

private theorem entry17203_f_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < f q := by
  rw [entry17203_f_eq q hq0 hq1]
  exact RNotes.PartI.Chapter02.T1RRAnalytic.E_pos q hq0 hq1

private theorem entry17203_euler_real (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    eulerF (q : ℂ) = (f q : ℂ) := by
  rw [entry17203_f_eq q hq0 hq1]
  change RNotes.eulerFunction (q : ℂ) =
    (RNotes.PartI.Chapter02.T1RRAnalytic.E q : ℂ)
  exact (RNotes.PartI.Chapter02.T1RRAnalytic.E_cast q hq0 hq1).symm

private theorem entry17203_quot_real (x : ℝ) (hx : x < 0) (a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) :
    ch17EtaQuotient (x : ℂ) (a : ℝ) (b : ℝ) c =
      ((f (Real.exp x ^ a) / (rp (Real.exp x) c * f (Real.exp x ^ b)) : ℝ) : ℂ) := by
  have hq0 : 0 < Real.exp x := Real.exp_pos _
  have hq1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
  have ha0 : 0 < Real.exp x ^ a := pow_pos hq0 _
  have ha1 : Real.exp x ^ a < 1 := pow_lt_one₀ hq0.le hq1 ha
  have hb0 : 0 < Real.exp x ^ b := pow_pos hq0 _
  have hb1 : Real.exp x ^ b < 1 := pow_lt_one₀ hq0.le hq1 hb
  have he (n : ℕ) :
      Complex.exp (((n : ℝ) : ℂ) * (x : ℂ)) =
        ((Real.exp x ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.exp_nat_mul]
  have hc : Complex.exp ((c : ℂ) * (x : ℂ)) =
      (rp (Real.exp x) c : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    have hpow : (Real.exp x) ^ c = Real.exp (x * c) := by
      rw [Real.rpow_def_of_pos hq0, Real.log_exp]
    rw [mul_comm c x]
    exact congrArg (fun t : ℝ => (t : ℂ)) hpow.symm
  unfold ch17EtaQuotient
  rw [he a, he b, hc, entry17203_euler_real _ ha0 ha1,
    entry17203_euler_real _ hb0 hb1]
  <;> push_cast <;> rfl

private noncomputable def entry17203_u (z : ℂ) : ℂ :=
  ch17EtaQuotient z 1 5 (1 / 6)

private noncomputable def entry17203_v (z : ℂ) : ℂ :=
  ch17EtaQuotient z 4 20 (4 / 6)

private noncomputable def entry17203_den (u v : ℂ) : ℂ :=
  u / v + v / u

private noncomputable def entry17203_left (u v : ℂ) : ℂ :=
  (u * v) ^ 3 + (5 / (u * v)) ^ 3

private noncomputable def entry17203_right (u v : ℂ) : ℂ :=
  (u / v) ^ 5 + (v / u) ^ 5 -
    8 * ((u / v) ^ 3 + (v / u) ^ 3) + 4 * (u / v + v / u)

/-- Clear the possibly vanishing sum of ratios before analytic continuation. -/
private theorem entry17203_real (x : ℝ) (hx : x < 0) :
    entry17203_left (entry17203_u (x : ℂ)) (entry17203_v (x : ℂ)) *
        entry17203_den (entry17203_u (x : ℂ)) (entry17203_v (x : ℂ)) =
      entry17203_right (entry17203_u (x : ℂ)) (entry17203_v (x : ℂ)) *
        entry17203_den (entry17203_u (x : ℂ)) (entry17203_v (x : ℂ)) + 4 := by
  let q : ℝ := Real.exp x
  let U : ℝ := set1u q
  let V : ℝ := set1v q 4
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr hx
  have hu : entry17203_u (x : ℂ) = (U : ℂ) := by
    have hh := entry17203_quot_real x hx 1 5 (by decide) (by decide) (1 / 6)
    simpa only [entry17203_u, U, q, set1u, Nat.cast_one, Nat.cast_ofNat,
      pow_one] using hh
  have hv : entry17203_v (x : ℂ) = (V : ℂ) := by
    have hh := entry17203_quot_real x hx 4 20 (by decide) (by decide) (4 / 6)
    norm_num [entry17203_v, V, q, set1v] at hh ⊢ <;> exact hh
  have hpow (n : ℕ) (hn : n ≠ 0) : 0 < f (q ^ n) :=
    entry17203_f_pos _ (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 hn)
  have hU : 0 < U := by
    change 0 < f q / (rp q (1 / 6) * f (q ^ 5))
    exact div_pos (entry17203_f_pos q hq0 hq1)
      (mul_pos (Real.rpow_pos_of_pos hq0 _) (hpow 5 (by decide)))
  have hV : 0 < V := by
    change 0 < f (q ^ 4) / (rp q (4 / 6) * f (q ^ 20))
    exact div_pos (hpow 4 (by decide))
      (mul_pos (Real.rpow_pos_of_pos hq0 _) (hpow 20 (by decide)))
  have hs : U / V + V / U ≠ 0 :=
    (add_pos (div_pos hU hV) (div_pos hV hU)).ne'
  have h := RNotes.PartI.Chapter17.Entry_17_2_3.entry_17_2_3 q ⟨hq0, hq1⟩
  change (U * V) ^ 3 + (5 / (U * V)) ^ 3 =
    (U / V) ^ 5 + (V / U) ^ 5 -
      8 * ((U / V) ^ 3 + (V / U) ^ 3) + 4 * (U / V + V / U) +
      4 / (U / V + V / U) at h
  have hmul :
      ((U * V) ^ 3 + (5 / (U * V)) ^ 3) * (U / V + V / U) =
        ((U / V) ^ 5 + (V / U) ^ 5 -
          8 * ((U / V) ^ 3 + (V / U) ^ 3) +
          4 * (U / V + V / U)) * (U / V + V / U) + 4 := by
    calc
      _ = ((U / V) ^ 5 + (V / U) ^ 5 -
          8 * ((U / V) ^ 3 + (V / U) ^ 3) +
          4 * (U / V + V / U) + 4 / (U / V + V / U)) *
          (U / V + V / U) :=
        congrArg (fun t : ℝ => t * (U / V + V / U)) h
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hs]
  have hcast := congrArg (fun t : ℝ => (t : ℂ)) hmul
  push_cast at hcast
  rw [hu, hv]
  exact hcast

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open Set
open RNotes.PartI.Chapter17 (f rp set1u set1v)
theorem solution (w : ℂ) (hw : w.re < 0)
    (hden : (ch17EtaQuotient w 1 5 (1 / 6)) / (ch17EtaQuotient w 4 20 (4 / 6)) + (ch17EtaQuotient w 4 20 (4 / 6)) / (ch17EtaQuotient w 1 5 (1 / 6)) ≠ 0) :
    let u : ℂ := ch17EtaQuotient w 1 5 (1 / 6);
    let v : ℂ := ch17EtaQuotient w 4 20 (4 / 6);
    (((u * v) ^ 3) + ((5 / (u * v)) ^ 3)) = ((((((u / v) ^ 5) + ((v / u) ^ 5)) - (8 * (((u / v) ^ 3) + ((v / u) ^ 3)))) + (4 * ((u / v) + (v / u)))) + (4 / ((u / v) + (v / u)))) := by
  let D : Set ℂ := {z | z.re < 0}
  let L : ℂ → ℂ := fun z =>
    entry17203_left (entry17203_u z) (entry17203_v z) *
      entry17203_den (entry17203_u z) (entry17203_v z)
  let R : ℂ → ℂ := fun z =>
    entry17203_right (entry17203_u z) (entry17203_v z) *
      entry17203_den (entry17203_u z) (entry17203_v z) + 4
  have hD : IsOpen D := isOpen_lt Complex.continuous_re continuous_const
  have hDc : IsPreconnected D := (convex_halfSpace_re_lt 0).isPreconnected
  have hu (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℂ entry17203_u z :=
    entry17203_quot_diff z hz 1 5 (1 / 6) (by norm_num) (by norm_num)
  have hv (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℂ entry17203_v z :=
    entry17203_quot_diff z hz 4 20 (4 / 6) (by norm_num) (by norm_num)
  have hu0 (z : ℂ) (hz : z ∈ D) : entry17203_u z ≠ 0 :=
    entry17203_quot_ne z hz 1 5 (1 / 6) (by norm_num) (by norm_num)
  have hv0 (z : ℂ) (hz : z ∈ D) : entry17203_v z ≠ 0 :=
    entry17203_quot_ne z hz 4 20 (4 / 6) (by norm_num) (by norm_num)
  have hratio1 (z : ℂ) (hz : z ∈ D) :
      DifferentiableAt ℂ (fun t => entry17203_u t / entry17203_v t) z :=
    (hu z hz).div (hv z hz) (hv0 z hz)
  have hratio2 (z : ℂ) (hz : z ∈ D) :
      DifferentiableAt ℂ (fun t => entry17203_v t / entry17203_u t) z :=
    (hv z hz).div (hu z hz) (hu0 z hz)
  have hs (z : ℂ) (hz : z ∈ D) :
      DifferentiableAt ℂ
        (fun t => entry17203_den (entry17203_u t) (entry17203_v t)) z :=
    (hratio1 z hz).add (hratio2 z hz)
  have hL : DifferentiableOn ℂ L D := by
    intro z hz
    have hp := (hu z hz).mul (hv z hz)
    have h5 : DifferentiableAt ℂ (fun _ : ℂ => (5 : ℂ)) z := by fun_prop
    have hq := h5.div hp (mul_ne_zero (hu0 z hz) (hv0 z hz))
    exact (((hp.pow 3).add (hq.pow 3)).mul (hs z hz)).differentiableWithinAt
  have hR : DifferentiableOn ℂ R D := by
    intro z hz
    have h4 : DifferentiableAt ℂ (fun _ : ℂ => (4 : ℂ)) z := by fun_prop
    have h8 : DifferentiableAt ℂ (fun _ : ℂ => (8 : ℂ)) z := by fun_prop
    have h1 := hratio1 z hz
    have h2 := hratio2 z hz
    have hP := ((h1.pow 5).add (h2.pow 5)).sub
      (h8.mul ((h1.pow 3).add (h2.pow 3)))
    have hQ := hP.add (h4.mul (hs z hz))
    exact ((hQ.mul (hs z hz)).add h4).differentiableWithinAt
  have hbase : (-1 : ℂ) ∈ D := by
    change (-1 : ℂ).re < 0
    norm_num
  have hcl : (-1 : ℂ) ∈ closure ({z | L z = R z} \ {(-1 : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let x : ℝ := -1 - ε / 2
    have hx : x < 0 := by dsimp [x]; linarith
    refine ⟨(x : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact entry17203_real x hx
    · intro he
      have hh : (x : ℂ) = (-1 : ℂ) := Set.mem_singleton_iff.mp he
      have hh' := congrArg Complex.re hh
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hh'
      dsimp [x] at hh'
      linarith
    · have hsub : (-1 : ℂ) - (x : ℂ) = ((ε / 2 : ℝ) : ℂ) := by
        dsimp [x]
        push_cast <;> ring
      rw [dist_eq_norm, hsub, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
      linarith
  have hall := (hL.analyticOnNhd hD).eqOn_of_preconnected_of_mem_closure
    (hR.analyticOnNhd hD) hDc hbase hcl
  change entry17203_left (entry17203_u w) (entry17203_v w) =
    entry17203_right (entry17203_u w) (entry17203_v w) +
      4 / entry17203_den (entry17203_u w) (entry17203_v w)
  have hn : entry17203_den (entry17203_u w) (entry17203_v w) ≠ 0 := hden
  apply mul_right_cancel₀ hn
  calc
    _ = entry17203_right (entry17203_u w) (entry17203_v w) *
        entry17203_den (entry17203_u w) (entry17203_v w) + 4 :=
      hall (show w ∈ D from hw)
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hn]
