-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:24:55.633199+00:00
-- url     : https://prove2.me/submissions/2276f908-0775-4727-8ccb-7a7b02c98645

import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_42.hex_ad.Def_RNotes_PartI_Chapter17_Entry_17_2_10
import Mathlib
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_10`

Title: Eta quotient identity at n=4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.10, p. 382, eq. (17.2.29).
Follows from: `RNotes.PartI.Chapter17.Entry_17_2_10.entry_17_2_10`. Proves statement def `RNotes.PartI.Chapter17.e17210` of Statements.lean, which is Entry 17.2.10 with u = set3u q 4, v = set3v q 4 (prefactor exponents 3/24 and 15/24); compared u, v and the equation term by term. Confidence high.
Difference: domain: the node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only (real negative w = Real.log q). Non-real w needs an extra analytic-continuation step (both sides holomorphic on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions: ch17EtaQuotient w a b c = eulerF (exp (a w)) / (exp (c w) * eulerF (exp (b w))) with complex eulerF; rnote uses f q = (qPochhammerInfinity q q).re and real rpow q c. For real w = Real.log q these agree (Euler product real at real arguments, exp (c w) = q ^ c), so the node's u and v are the complex casts of rnote's real u and v (unchecked in Lean).
Difference: the equation itself is the same polynomial identity in u and v (same u, v prefactors and exponents).
-/
namespace RamanujanLostNotebook.PartI

open Set
open RNotes.PartI.Chapter17 (f rp set3u set3v domain e17210)

private def entry17210Half : Set ℂ := {z | z.re < 0}

private lemma entry17210_euler_diff :
    DifferentiableOn ℂ eulerF (Metric.ball (0 : ℂ) 1) := by
  have hfun : eulerF = (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) := by
    funext q
    unfold eulerF qPochInf
    apply tprod_congr
    intro n
    rw [pow_succ']
  rw [hfun]
  exact ModularForm.differentiableOn_tprod_one_sub_pow

private lemma entry17210_euler_ne (q : ℂ) (hq : ‖q‖ < 1) :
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

private lemma entry17210_exp_norm (z : ℂ) (a : ℝ) (hz : z.re < 0)
    (ha : 0 < a) : ‖Complex.exp ((a : ℂ) * z)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simpa [Complex.mul_re] using mul_neg_of_pos_of_neg ha hz

private lemma entry17210_eta_ne (z : ℂ) (hz : z ∈ entry17210Half)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ch17EtaQuotient z a b c ≠ 0 := by
  unfold ch17EtaQuotient
  exact div_ne_zero
    (entry17210_euler_ne _ (entry17210_exp_norm z a hz ha))
    (mul_ne_zero (Complex.exp_ne_zero _)
      (entry17210_euler_ne _ (entry17210_exp_norm z b hz hb)))

private lemma entry17210_eta_diff (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℂ (fun z => ch17EtaQuotient z a b c) entry17210Half := by
  have he (d : ℝ) : DifferentiableOn ℂ
      (fun z : ℂ => Complex.exp ((d : ℂ) * z)) entry17210Half := by
    fun_prop
  have hp (d : ℝ) (hd : 0 < d) : DifferentiableOn ℂ
      (fun z : ℂ => eulerF (Complex.exp ((d : ℂ) * z))) entry17210Half := by
    apply entry17210_euler_diff.comp (he d)
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact entry17210_exp_norm z d hz hd
  change DifferentiableOn ℂ (fun z : ℂ =>
    eulerF (Complex.exp ((a : ℂ) * z)) /
      (Complex.exp ((c : ℂ) * z) * eulerF (Complex.exp ((b : ℂ) * z))))
    entry17210Half
  exact (hp a ha).div ((he c).mul (hp b hb)) (fun z hz =>
    mul_ne_zero (Complex.exp_ne_zero _)
      (entry17210_euler_ne _ (entry17210_exp_norm z b hz hb)))

private lemma entry17210_f_cast (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (f q : ℂ) = eulerF (q : ℂ) := by
  have h := RNotes.PartI.Chapter02.Euler251Products.poch_cast q q
    (by simpa [abs_of_pos hq0] using hq1)
  have hre : f q = RNotes.PartI.Chapter02.qPochR q q := by
    simpa only [f, Complex.ofReal_re] using (congrArg Complex.re h).symm
  rw [hre]
  exact h

private lemma entry17210_exp_nat (x : ℝ) (n : ℕ) :
    Complex.exp (((n : ℝ) : ℂ) * (x : ℂ)) =
      ((Real.exp x ^ n : ℝ) : ℂ) := by
  rw [Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_exp]
  exact Complex.exp_nat_mul (x : ℂ) n

private lemma entry17210_exp_rpow (x c : ℝ) :
    Complex.exp ((c : ℂ) * (x : ℂ)) = (rp (Real.exp x) c : ℂ) := by
  calc
    Complex.exp ((c : ℂ) * (x : ℂ)) = (Real.exp (x * c) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_mul, mul_comm (x : ℂ) (c : ℂ)]
    _ = (rp (Real.exp x) c : ℂ) :=
      congrArg (fun t : ℝ => (t : ℂ)) (Real.exp_mul x c)

private lemma entry17210_eta_cast (x : ℝ) (hx : x < 0) (a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) :
    ch17EtaQuotient (x : ℂ) (a : ℝ) (b : ℝ) c =
      ((f (Real.exp x ^ a) /
        (rp (Real.exp x) c * f (Real.exp x ^ b)) : ℝ) : ℂ) := by
  have h0 := Real.exp_pos x
  have h1 := Real.exp_lt_one_iff.mpr hx
  have hfa := entry17210_f_cast (Real.exp x ^ a)
    (pow_pos h0 a) (pow_lt_one₀ h0.le h1 ha)
  have hfb := entry17210_f_cast (Real.exp x ^ b)
    (pow_pos h0 b) (pow_lt_one₀ h0.le h1 hb)
  unfold ch17EtaQuotient
  rw [entry17210_exp_nat x a, entry17210_exp_nat x b, entry17210_exp_rpow x c,
    ← hfa, ← hfb, Complex.ofReal_div, Complex.ofReal_mul]

private lemma entry17210_real (x : ℝ) (hx : x < 0) :
    let u := ch17EtaQuotient (x : ℂ) 1 4 (3 / 24)
    let v := ch17EtaQuotient (x : ℂ) 5 20 (15 / 24)
    (u * v)^2 + (4 / (u * v))^2 =
      (v / u)^3 + (u / v)^3 - 5 * (v / u + u / v) := by
  let q : ℝ := Real.exp x
  have hu : ch17EtaQuotient (x : ℂ) 1 4 (3 / 24) = (set3u q 4 : ℂ) := by
    have hc := entry17210_eta_cast x hx 1 4 (by decide) (by decide) (3 / 24)
    norm_num [set3u, q] at hc ⊢ <;> exact hc
  have hv : ch17EtaQuotient (x : ℂ) 5 20 (15 / 24) = (set3v q 4 : ℂ) := by
    have hc := entry17210_eta_cast x hx 5 20 (by decide) (by decide) (15 / 24)
    norm_num [set3v, q] at hc ⊢ <;> exact hc
  have h := RNotes.PartI.Chapter17.Entry_17_2_10.entry_17_2_10 q
  unfold e17210 at h
  have hr := h (show domain q from
    ⟨Real.exp_pos x, Real.exp_lt_one_iff.mpr hx⟩)
  change (set3u q 4 * set3v q 4)^2 + (4 / (set3u q 4 * set3v q 4))^2 =
    (set3v q 4 / set3u q 4)^3 + (set3u q 4 / set3v q 4)^3 -
      5 * (set3v q 4 / set3u q 4 + set3u q 4 / set3v q 4) at hr
  dsimp only
  rw [hu, hv]
  exact_mod_cast hr

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Set
open RNotes.PartI.Chapter17 (f rp set3u set3v domain e17210)
theorem solution (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaQuotient w 1 4 (3 / 24);
    let v : ℂ := ch17EtaQuotient w 5 20 (15 / 24);
    (((u * v) ^ 2) + ((4 / (u * v)) ^ 2)) = ((((v / u) ^ 3) + ((u / v) ^ 3)) - (5 * ((v / u) + (u / v)))) := by
  let U : ℂ → ℂ := fun z => ch17EtaQuotient z 1 4 (3 / 24)
  let V : ℂ → ℂ := fun z => ch17EtaQuotient z 5 20 (15 / 24)
  let L : ℂ → ℂ := fun z => (U z * V z)^2 + (4 / (U z * V z))^2
  let R : ℂ → ℂ := fun z =>
    (V z / U z)^3 + (U z / V z)^3 - 5 * (V z / U z + U z / V z)
  have hu : DifferentiableOn ℂ U entry17210Half :=
    entry17210_eta_diff 1 4 (3 / 24) (by norm_num) (by norm_num)
  have hv : DifferentiableOn ℂ V entry17210Half :=
    entry17210_eta_diff 5 20 (15 / 24) (by norm_num) (by norm_num)
  have hun : ∀ z ∈ entry17210Half, U z ≠ 0 := fun z hz =>
    entry17210_eta_ne z hz 1 4 (3 / 24) (by norm_num) (by norm_num)
  have hvn : ∀ z ∈ entry17210Half, V z ≠ 0 := fun z hz =>
    entry17210_eta_ne z hz 5 20 (15 / 24) (by norm_num) (by norm_num)
  have hfour : DifferentiableOn ℂ (fun _ : ℂ => (4 : ℂ)) entry17210Half := by
    fun_prop
  have hfive : DifferentiableOn ℂ (fun _ : ℂ => (5 : ℂ)) entry17210Half := by
    fun_prop
  have hL : DifferentiableOn ℂ L entry17210Half := by
    exact ((hu.mul hv).pow 2).add
      ((hfour.div (hu.mul hv) (fun z hz => mul_ne_zero (hun z hz) (hvn z hz))).pow 2)
  have hR : DifferentiableOn ℂ R entry17210Half := by
    exact (((hv.div hu hun).pow 3).add ((hu.div hv hvn).pow 3)).sub
      (hfive.mul ((hv.div hu hun).add (hu.div hv hvn)))
  have hopen : IsOpen entry17210Half :=
    isOpen_lt Complex.continuous_re continuous_const
  have hconn : IsPreconnected entry17210Half :=
    (convex_halfSpace_re_lt 0).isPreconnected
  let z₀ : ℂ := ((-1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ entry17210Half := by
    change ((-1 : ℝ) : ℂ).re < 0
    norm_num
  have hacc : z₀ ∈ closure ({z : ℂ | L z = R z} \ {z₀}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let x : ℝ := -1 - ε / 2
    have hx : x < 0 := by dsimp [x]; linarith
    refine ⟨(x : ℂ), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact entry17210_real x hx
      · change (x : ℂ) ≠ z₀
        intro h
        have heq : x = -1 := by
          simpa [z₀] using congrArg Complex.re h
        dsimp [x] at heq
        linarith
    · change dist ((-1 : ℝ) : ℂ) (x : ℂ) < ε
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      dsimp [x]
      rw [abs_of_nonneg (show 0 ≤ (-1 : ℝ) - (-1 - ε / 2) by linarith)]
      linarith
  have heq : EqOn L R entry17210Half :=
    (hL.analyticOnNhd hopen).eqOn_of_preconnected_of_mem_closure
      (hR.analyticOnNhd hopen) hconn hz₀ hacc
  exact heq hw
