-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:14:03.416131+00:00
-- url     : https://prove2.me/submissions/fde74c75-2fec-49ba-8c9e-4a4edaf66ece

import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_c3.hex_e6.Def_RNotes_PartI_Chapter17_Entry_17_2_2
import Mathlib
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_2`

Title: Eta quotient identity at n=3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.2, p. 375.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_2_2.entry_17_2_2` (module `RNotes.PartI.Chapter17.Entry_17_2_2`), which proves statement `RNotes.PartI.Chapter17.e17202` of `RNotes.PartI.Chapter17.Statements` for all real parameters. Here u = set1u q and v = set1v q 3.
Difference: variable and domain. The node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only, i.e. real negative w = Real.log q. The node for non-real w needs an extra analytic-continuation step (both sides holomorphic in w on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions. ch17EtaQuotient w a b c = eulerF (exp (a w)) / (exp (c w) * eulerF (exp (b w))) with complex eulerF q = qPochInf q q; rnote uses f q = (qPochhammerInfinity q q).re and real rpow q ^ c. For real w = Real.log q these are the same Euler product (real-valued at real arguments) and exp (c w) = q ^ c, so u and v are the complex casts of rnote's real u and v (unchecked in Lean).
Difference: none in the equation itself (same polynomial identity in u and v).
-/
namespace RamanujanLostNotebook.PartI

open Set
open scoped BigOperators Topology
open RNotes.PartI.Chapter17 (f rp set1u set1v domain e17202)

private def entry1722Half : Set ℂ := {z | z.re < 0}

private lemma entry1722_euler_diff :
    DifferentiableOn ℂ eulerF (Metric.ball (0 : ℂ) 1) := by
  have hfun : eulerF = (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) := by
    funext q
    unfold eulerF qPochInf
    apply tprod_congr
    intro n
    rw [pow_succ']
  rw [hfun]
  exact ModularForm.differentiableOn_tprod_one_sub_pow

private lemma entry1722_euler_ne (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 := by
  change RNotes.qPochhammerInfinity q q ≠ 0
  apply RNotes.qPochhammerInfinity_ne_zero q q hq
  intro n
  unfold RNotes.qPochhammerFactor
  apply sub_ne_zero.mpr
  intro h
  have hn : ‖q * q ^ n‖ < 1 := by
    rw [← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [← h, norm_one] at hn
  exact (lt_irrefl (1 : ℝ)) hn

private lemma entry1722_exp_norm (z : ℂ) (a : ℝ) (hz : z.re < 0)
    (ha : 0 < a) : ‖Complex.exp ((a : ℂ) * z)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simpa [Complex.mul_re] using mul_neg_of_pos_of_neg ha hz

private lemma entry1722_eta_ne (z : ℂ) (hz : z ∈ entry1722Half)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ch17EtaQuotient z a b c ≠ 0 := by
  unfold ch17EtaQuotient
  exact div_ne_zero
    (entry1722_euler_ne _ (entry1722_exp_norm z a hz ha))
    (mul_ne_zero (Complex.exp_ne_zero _)
      (entry1722_euler_ne _ (entry1722_exp_norm z b hz hb)))

private lemma entry1722_eta_diff (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℂ (fun z => ch17EtaQuotient z a b c) entry1722Half := by
  have he (d : ℝ) : DifferentiableOn ℂ
      (fun z : ℂ => Complex.exp ((d : ℂ) * z)) entry1722Half := by
    fun_prop
  have hp (d : ℝ) (hd : 0 < d) : DifferentiableOn ℂ
      (fun z : ℂ => eulerF (Complex.exp ((d : ℂ) * z))) entry1722Half := by
    apply entry1722_euler_diff.comp (he d)
    intro z hz
    change Complex.exp ((d : ℂ) * z) ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right]
    exact entry1722_exp_norm z d hz hd
  change DifferentiableOn ℂ (fun z : ℂ =>
    eulerF (Complex.exp ((a : ℂ) * z)) /
      (Complex.exp ((c : ℂ) * z) * eulerF (Complex.exp ((b : ℂ) * z))))
    entry1722Half
  exact (hp a ha).div ((he c).mul (hp b hb)) (fun z hz =>
    mul_ne_zero (Complex.exp_ne_zero _)
      (entry1722_euler_ne _ (entry1722_exp_norm z b hz hb)))

private lemma entry1722_f_cast (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (f q : ℂ) = eulerF (q : ℂ) := by
  have h := RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast q q
    (by simpa [abs_of_pos hq0] using hq1)
  have hre : f q = RNotes.PartI.Chapter02.qPochR q q := by
    simpa only [f, Complex.ofReal_re] using (congrArg Complex.re h).symm
  rw [hre]
  exact h

private lemma entry1722_exp_nat (x : ℝ) (n : ℕ) :
    Complex.exp (((n : ℝ) : ℂ) * (x : ℂ)) =
      ((Real.exp x ^ n : ℝ) : ℂ) := by
  rw [Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_exp]
  exact Complex.exp_nat_mul (x : ℂ) n

private lemma entry1722_exp_rpow (x c : ℝ) :
    Complex.exp ((c : ℂ) * (x : ℂ)) = (rp (Real.exp x) c : ℂ) := by
  have hpow : (Real.exp x) ^ c = Real.exp (x * c) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
  calc
    Complex.exp ((c : ℂ) * (x : ℂ)) =
        (Real.exp (x * c) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_mul, mul_comm (x : ℂ) (c : ℂ)]
    _ = (rp (Real.exp x) c : ℂ) := by
      exact congrArg (fun t : ℝ => (t : ℂ)) hpow.symm

private lemma entry1722_eta_cast (x : ℝ) (hx : x < 0) (a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) :
    ch17EtaQuotient (x : ℂ) (a : ℝ) (b : ℝ) c =
      ((f (Real.exp x ^ a) /
        (rp (Real.exp x) c * f (Real.exp x ^ b)) : ℝ) : ℂ) := by
  have h0 := Real.exp_pos x
  have h1 := Real.exp_lt_one_iff.mpr hx
  have hfa := entry1722_f_cast (Real.exp x ^ a)
    (pow_pos h0 a) (pow_lt_one₀ h0.le h1 ha)
  have hfb := entry1722_f_cast (Real.exp x ^ b)
    (pow_pos h0 b) (pow_lt_one₀ h0.le h1 hb)
  unfold ch17EtaQuotient
  rw [entry1722_exp_nat x a, entry1722_exp_nat x b, entry1722_exp_rpow x c,
    ← hfa, ← hfb, Complex.ofReal_div, Complex.ofReal_mul]

private lemma entry1722_real (x : ℝ) (hx : x < 0) :
    let u := ch17EtaQuotient (x : ℂ) 1 5 (1 / 6)
    let v := ch17EtaQuotient (x : ℂ) 3 15 (3 / 6)
    (u * v)^3 + (5 / (u * v))^3 =
      -((u / v)^6 - (v / u)^6) - 9 * ((u / v)^3 + (v / u)^3) := by
  let q : ℝ := Real.exp x
  have hu : ch17EtaQuotient (x : ℂ) 1 5 (1 / 6) = (set1u q : ℂ) := by
    simpa [set1u, q] using
      (entry1722_eta_cast x hx 1 5 (by decide) (by decide) (1 / 6))
  have hv : ch17EtaQuotient (x : ℂ) 3 15 (3 / 6) = (set1v q 3 : ℂ) := by
    simpa [set1v, q] using
      (entry1722_eta_cast x hx 3 15 (by decide) (by decide) (3 / 6))
  have h := RNotes.PartI.Chapter17.Entry_17_2_2.entry_17_2_2 q
  unfold e17202 at h
  have hr := h (show domain q from
    ⟨Real.exp_pos x, Real.exp_lt_one_iff.mpr hx⟩)
  change (set1u q * set1v q 3)^3 + (5 / (set1u q * set1v q 3))^3 =
    -((set1u q / set1v q 3)^6 - (set1v q 3 / set1u q)^6) -
      9 * ((set1u q / set1v q 3)^3 + (set1v q 3 / set1u q)^3) at hr
  dsimp only
  rw [hu, hv]
  first
  | exact_mod_cast hr
  | have hc := congrArg (fun t : ℝ => (t : ℂ)) hr
    push_cast at hc
    exact hc

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Set
open scoped BigOperators Topology
open RNotes.PartI.Chapter17 (f rp set1u set1v domain e17202)
theorem solution (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaQuotient w 1 5 (1 / 6);
    let v : ℂ := ch17EtaQuotient w 3 15 (3 / 6);
    (((u * v) ^ 3) + ((5 / (u * v)) ^ 3)) = ((-(((u / v) ^ 6) - ((v / u) ^ 6))) - (9 * (((u / v) ^ 3) + ((v / u) ^ 3)))) := by
  let U : ℂ → ℂ := fun z => ch17EtaQuotient z 1 5 (1 / 6)
  let V : ℂ → ℂ := fun z => ch17EtaQuotient z 3 15 (3 / 6)
  let L : ℂ → ℂ := fun z => (U z * V z)^3 + (5 / (U z * V z))^3
  let R : ℂ → ℂ := fun z =>
    -((U z / V z)^6 - (V z / U z)^6) -
      9 * ((U z / V z)^3 + (V z / U z)^3)
  have hu : DifferentiableOn ℂ U entry1722Half :=
    entry1722_eta_diff 1 5 (1 / 6) (by norm_num) (by norm_num)
  have hv : DifferentiableOn ℂ V entry1722Half :=
    entry1722_eta_diff 3 15 (3 / 6) (by norm_num) (by norm_num)
  have hun : ∀ z ∈ entry1722Half, U z ≠ 0 := fun z hz =>
    entry1722_eta_ne z hz 1 5 (1 / 6) (by norm_num) (by norm_num)
  have hvn : ∀ z ∈ entry1722Half, V z ≠ 0 := fun z hz =>
    entry1722_eta_ne z hz 3 15 (3 / 6) (by norm_num) (by norm_num)
  have hfive : DifferentiableOn ℂ (fun _ : ℂ => (5 : ℂ)) entry1722Half := by
    fun_prop
  have hnine : DifferentiableOn ℂ (fun _ : ℂ => (9 : ℂ)) entry1722Half := by
    fun_prop
  have hUV : DifferentiableOn ℂ (fun z => U z * V z) entry1722Half :=
    hu.mul hv
  have hUVn : ∀ z ∈ entry1722Half, U z * V z ≠ 0 := fun z hz =>
    mul_ne_zero (hun z hz) (hvn z hz)
  have huv : DifferentiableOn ℂ (fun z => U z / V z) entry1722Half :=
    hu.div hv hvn
  have hvu : DifferentiableOn ℂ (fun z => V z / U z) entry1722Half :=
    hv.div hu hun
  have hL : DifferentiableOn ℂ L entry1722Half :=
    (hUV.pow 3).add ((hfive.div hUV hUVn).pow 3)
  have hR : DifferentiableOn ℂ R entry1722Half :=
    (((huv.pow 6).sub (hvu.pow 6)).neg).sub
      (hnine.mul ((huv.pow 3).add (hvu.pow 3)))
  have hopen : IsOpen entry1722Half :=
    isOpen_lt Complex.continuous_re continuous_const
  have hconn : IsPreconnected entry1722Half :=
    (convex_halfSpace_re_lt 0).isPreconnected
  let z₀ : ℂ := ((-1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ entry1722Half := by
    change ((-1 : ℝ) : ℂ).re < 0
    norm_num
  have hacc : z₀ ∈ closure ({z : ℂ | L z = R z} \ {z₀}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let x : ℝ := -1 - ε / 2
    have hx : x < 0 := by dsimp [x]; linarith
    refine ⟨(x : ℂ), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact entry1722_real x hx
      · change (x : ℂ) ≠ z₀
        intro h
        have heq : x = -1 := by
          simpa [z₀] using congrArg Complex.re h
        dsimp [x] at heq
        linarith
    · change dist ((-1 : ℝ) : ℂ) (x : ℂ) < ε
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      change |(-1 : ℝ) - (-1 - ε / 2)| < ε
      rw [abs_of_nonneg (show 0 ≤ (-1 : ℝ) - (-1 - ε / 2) by linarith)]
      linarith
  have heq : EqOn L R entry1722Half :=
    (hL.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
      (hR.analyticOnNhd hopen) hconn hz₀
      (mem_closure_ne_iff_frequently_within.mp hacc)
  exact heq (show w ∈ entry1722Half from hw)
