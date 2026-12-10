-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_7_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:23.165841+00:00
-- url     : https://prove2.me/submissions/f3f83ec7-a28d-4445-8149-d1f144ecc0b1

import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
import Definitions.hex_06.hex_28.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Proof
import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_7_3_1`

Title: Rogers–Ramanujan limit.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Corollary 7.3.1, p. 192.
Follows from: only in part, from `RNotes.PartI.Chapter07.Entry_7_4_1_Proof.entry_7_4_1_cubic`. Follows (not stated) from entry_7_4_1_cubic at a=1: R(1,x) - leadingFactor 1 * exp(x/5) = o(x^3), where leadingFactor 1 = 2/(1+sqrt 5) = (sqrt 5 - 1)/2 and exponentPrefix 1 x = x/5; with `Entry_7_4_1_Components.R_converges` for convergence for every x>0. No theorem states e^(-x/5) R(1,e^-x) -> (sqrt 5 - 1)/2. Confidence low-medium.
Difference: rnote has no statement of the limit itself; it follows from the a=1 case of the cubic expansion plus a short computation.
Difference: rnote `Entry_7_4_1.R a x = limUnder atTop (fun n => 1 / tail a x n 0)` (backward real tails with numerators a*exp(-(k+1)x)); platform `ch07RR 1 x` and `ch07CFConverges (ch07RRNumerator 1 x) ...`; agreement unchecked.
Difference: rnote gives only existence of the limit (`R_converges`, a>0, x>0), not positivity `0 < ch07RR 1 x` (the bound R_mem_Icc_zero_one is private) nor the `ch07CFConverges` form (eventual nonzero continuant denominators, complex convergents).
Difference: rnote's expansion is in the form R a x - c0 * exp(prefix) = o(x^3) on the right of 0; the node needs only the limit of exp(-x/5)*R.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes.PartI.Chapter07.Entry_7_4_1_Components
open RNotes.PartI.Chapter03.RRConvergentBridge
open scoped Topology

noncomputable section

private def c731Z (x : ℝ) : ℂ := (Real.exp (-x) : ℂ)

private lemma c731_exp_pow (x : ℝ) (n : ℕ) :
    (Real.exp (-(n : ℝ)*x) : ℂ) = c731Z x ^ n := by
  have he : -(n : ℝ)*x = (n : ℝ)*(-x) := by ring
  unfold c731Z
  rw [he, Real.exp_nat_mul, Complex.ofReal_pow]

private lemma c731_num (x : ℝ) (n : ℕ) :
    ch07RRNumerator 1 x n = c731Z x ^ n := by
  change ((1 * Real.exp (-(n : ℝ)*x) : ℝ) : ℂ) = _
  simpa only [one_mul] using c731_exp_pow x n

-- For positive real nomes every shifted forward continuant is a
-- strictly positive real number, viewed in the complex field.
private lemma c731_K_pos (x : ℝ) :
    ∀ n k : ℕ, ∃ v : ℝ, 0 < v ∧ K (c731Z x) k n = (v : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n with
    | 0 => exact ⟨1, by norm_num, by simp⟩
    | 1 => exact ⟨1, by norm_num, by simp⟩
    | m+2 =>
      obtain ⟨v,hv,hKv⟩ := ih (m+1) (by omega) k
      obtain ⟨w,hw,hKw⟩ := ih m (by omega) k
      refine ⟨v+(Real.exp (-x))^(k+m+1)*w, by positivity, ?_⟩
      rw [K_step,hKv,hKw]
      simp only [c731Z,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]

private lemma c731_K_ne (x : ℝ) (k n : ℕ) :
    K (c731Z x) k n ≠ 0 := by
  obtain ⟨v,hv,hK⟩ := c731_K_pos x n k
  rw [hK]
  exact_mod_cast (ne_of_gt hv)

-- The platform's reciprocal continuants use the same shifted K,
-- with indices n and n+1 respectively.
private lemma c731_cont (x : ℝ) :
    ∀ n : ℕ, ch07Continuants (ch07RRNumerator 1 x) (fun _ => 1) n =
      (K (c731Z x) 1 n,K (c731Z x) 0 (n+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [ch07Continuants]
    | 1 =>
      change ((1:ℂ),1+ch07RRNumerator 1 x 1) =
        (K (c731Z x) 1 1,K (c731Z x) 0 2)
      rw [c731_num,K_step (c731Z x) 0 0]
      simp
    | m+2 =>
      change
        ((1*(ch07Continuants (ch07RRNumerator 1 x) (fun _ => 1) (m+1)).1+
            ch07RRNumerator 1 x (m+2)*
              (ch07Continuants (ch07RRNumerator 1 x) (fun _ => 1) m).1,
          1*(ch07Continuants (ch07RRNumerator 1 x) (fun _ => 1) (m+1)).2+
            ch07RRNumerator 1 x (m+2)*
              (ch07Continuants (ch07RRNumerator 1 x) (fun _ => 1) m).2)) =
          (K (c731Z x) 1 (m+2),K (c731Z x) 0 ((m+1)+2))
      rw [ih (m+1) (by omega),ih m (by omega),c731_num,
        K_step (c731Z x) 1 m,K_step (c731Z x) 0 (m+1)]
      simp only [Prod.fst,Prod.snd,one_mul,Nat.zero_add,
        show 1+m+1=m+2 by omega]

private lemma c731_tail_cast (x : ℝ) (n k : ℕ) :
    (tail 1 x n k : ℂ) = RNotes.PartI.Chapter03.cfTail (c731Z x) n k := by
  induction n generalizing k with
  | zero => simp [tail,RNotes.PartI.Chapter03.cfTail]
  | succ n ih =>
    change ((1 + 1 * Real.exp (-((k+1 : ℕ) : ℝ)*x) /
        tail 1 x n (k+1) : ℝ) : ℂ) =
      1 + c731Z x ^ (k+1) / RNotes.PartI.Chapter03.cfTail (c731Z x) n (k+1)
    simp only [one_mul,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_one,ih,c731_exp_pow]

private lemma c731_finite (x : ℝ) (n : ℕ) :
    ch07Convergent (ch07RRNumerator 1 x) (fun _ => 1) n =
      ((1 / tail 1 x n 0 : ℝ) : ℂ) := by
  have hreg : TailRegular (c731Z x) n 0 := by
    intro i _
    exact c731_K_ne x (0+i) (n+1-i)
  unfold ch07Convergent
  rw [c731_cont x n]
  change K (c731Z x) 1 n / K (c731Z x) 0 (n+1) =
    ((1 / tail 1 x n 0 : ℝ) : ℂ)
  rw [Complex.ofReal_div,Complex.ofReal_one,c731_tail_cast,
    cfTail_eq_continuant_of_regular (c731Z x) n 0 hreg]
  field_simp [c731_K_ne x 1 n,c731_K_ne x 0 (n+1)] <;> ring

private lemma c731_RR_eq (x : ℝ) : ch07RR 1 x = R 1 x := by
  have he :
      (fun n : ℕ => (ch07Convergent (ch07RRNumerator 1 x) (fun _ => 1) n).re) =
      (fun n : ℕ => 1 / tail 1 x n 0) := by
    funext n
    change (ch07Convergent (ch07RRNumerator 1 x) (fun _ => 1) n).re =
      1 / tail 1 x n 0
    simp only [c731_finite,Complex.ofReal_re]
  unfold ch07RR R
  rw [he]

private lemma c731_real_lim (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => 1 / tail 1 x n 0) atTop (nhds (R 1 x)) := by
  obtain ⟨L,hL⟩ := R_converges 1 x (by norm_num) hx
  have hR : R 1 x = L := by
    unfold R
    exact hL.limUnder_eq
  rw [hR]
  exact hL

-- Strict positivity is not inferred merely from positive approximants:
-- their reciprocals have this uniform positive lower bound.
private lemma c731_tail_upper (x : ℝ) (n : ℕ) :
    tail 1 x n 0 ≤ 1+Real.exp (-x) := by
  cases n with
  | zero =>
    change (1:ℝ) ≤ 1+Real.exp (-x)
    linarith [Real.exp_pos (-x)]
  | succ n =>
    have ht : 1 ≤ tail 1 x n 1 := tail_ge_one 1 x (by norm_num) n 1
    have hd : Real.exp (-x) / tail 1 x n 1 ≤ Real.exp (-x) :=
      div_le_self (Real.exp_nonneg _) ht
    rw [tail_recurrence 1 x n 0]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, neg_one_mul]
    linarith only [hd]

private lemma c731_Rpos (x : ℝ) (hx : 0 < x) : 0 < R 1 x := by
  have hc : 0 < 1+Real.exp (-x) := by positivity
  have hb : 1/(1+Real.exp (-x)) ≤ R 1 x := by
    apply ge_of_tendsto' (c731_real_lim x hx)
    intro n
    have htn : 0 < tail 1 x n 0 := by
      linarith [tail_ge_one 1 x (by norm_num) n 0]
    exact (div_le_div_iff₀ hc htn).2 (by
      simpa only [one_mul] using c731_tail_upper x n)
  exact (div_pos (by norm_num : (0:ℝ)<1) hc).trans_le hb

private lemma c731_converges (x : ℝ) (hx : 0 < x) :
    ch07CFConverges (ch07RRNumerator 1 x) (fun _ => 1) ((ch07RR 1 x : ℝ) : ℂ) := by
  unfold ch07CFConverges
  constructor
  · exact Eventually.of_forall fun n => by
      rw [c731_cont x n]
      exact c731_K_ne x 0 (n+1)
  · have hcast : Tendsto (fun y : ℝ => (y : ℂ))
        (nhds (R 1 x)) (nhds ((R 1 x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt
    have ht : Tendsto (fun n : ℕ => ((1 / tail 1 x n 0 : ℝ) : ℂ))
        atTop (nhds ((R 1 x : ℝ) : ℂ)) :=
      hcast.comp (c731_real_lim x hx)
    have he : ch07Convergent (ch07RRNumerator 1 x) (fun _ => 1) =
        (fun n : ℕ => ((1 / tail 1 x n 0 : ℝ) : ℂ)) :=
      funext (c731_finite x)
    rw [c731_RR_eq x,he]
    exact ht

private lemma c731_leading : leadingFactor 1 = (Real.sqrt 5-1)/2 := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hd : 1+Real.sqrt 5 ≠ 0 := by positivity
  unfold leadingFactor
  norm_num only [mul_one,show (1:ℝ)+4=5 by norm_num]
  field_simp [hd] <;> nlinarith [hs]

private lemma c731_Rlim :
    Tendsto (fun x : ℝ => R 1 x) atZeroPos (nhds (leadingFactor 1)) := by
  have hsmall := RNotes.PartI.Chapter07.Entry_7_4_1_Proof.entry_7_4_1_cubic
    1 (by norm_num)
  have ht3 : Tendsto (fun x : ℝ => x^3) atZeroPos (nhds 0) := by
    have ht : Tendsto (fun x : ℝ => x^3) (nhds (0:ℝ)) (nhds ((0:ℝ)^3)) :=
      (continuousAt_id.pow 3).tendsto
    simpa only [zero_pow (by decide : (3:ℕ)≠0)] using
      ht.mono_left (show atZeroPos ≤ nhds (0:ℝ) from nhdsWithin_le_nhds)
  have herr : Tendsto (fun x : ℝ => R 1 x-cubicApprox 1 x) atZeroPos (nhds 0) :=
    hsmall.tendsto_zero_of_tendsto ht3
  have hc : ContinuousAt (fun x : ℝ => cubicApprox 1 x) 0 := by
    unfold cubicApprox exponentPrefix
    fun_prop
  have hzero : cubicApprox 1 0 = leadingFactor 1 := by
    simp [cubicApprox,exponentPrefix]
  have ha : Tendsto (fun x : ℝ => cubicApprox 1 x) atZeroPos (nhds (leadingFactor 1)) := by
    rw [← hzero]
    exact hc.tendsto.mono_left (show atZeroPos ≤ nhds (0:ℝ) from nhdsWithin_le_nhds)
  have ht := herr.add ha
  have he : (fun x : ℝ => R 1 x-cubicApprox 1 x+cubicApprox 1 x) =
      (fun x : ℝ => R 1 x) := by
    funext x
    exact sub_add_cancel _ _
  change Tendsto (fun x : ℝ => R 1 x-cubicApprox 1 x+cubicApprox 1 x)
    atZeroPos (nhds (0+leadingFactor 1)) at ht
  rw [he,zero_add] at ht
  exact ht

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes.PartI.Chapter07.Entry_7_4_1_Components
open RNotes.PartI.Chapter03.RRConvergentBridge
open scoped Topology
theorem solution :
    (∀ x : ℝ, 0 < x → 0 < ch07RR 1 x ∧
      ch07CFConverges (ch07RRNumerator 1 x) (fun _ => 1) ((ch07RR 1 x : ℝ) : ℂ)) ∧
    Filter.Tendsto (fun x : ℝ => Real.exp (-x / 5) * ch07RR 1 x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sqrt 5 - 1) / 2)) := by
  constructor
  · intro x hx
    constructor
    · rw [c731_RR_eq x]
      exact c731_Rpos x hx
    · exact c731_converges x hx
  · simp_rw [c731_RR_eq]
    change Tendsto (fun x : ℝ => Real.exp (-x/5)*R 1 x)
      atZeroPos (nhds ((Real.sqrt 5-1)/2))
    have he : Tendsto (fun x : ℝ => Real.exp (-x/5)) atZeroPos (nhds 1) := by
      have hc : ContinuousAt (fun x : ℝ => Real.exp (-x/5)) 0 := by fun_prop
      have ht := hc.tendsto.mono_left
        (show atZeroPos ≤ nhds (0:ℝ) from nhdsWithin_le_nhds)
      simpa using ht
    rw [← c731_leading]
    simpa only [one_mul] using he.mul c731_Rlim
