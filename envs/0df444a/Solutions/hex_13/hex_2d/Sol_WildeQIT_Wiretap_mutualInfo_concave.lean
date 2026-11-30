-- Prove2me | solution 1 for WildeQIT.Wiretap.mutualInfo_concave
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:47:48.292013+00:00
-- url     : https://prove2.me/submissions/741fd135-09ac-4902-9117-76e90d9be364

import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo
import Definitions.hex_11.hex_ac.Def_WiretapFeedback_jointLaw
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCB
open WildeQIT

theorem logb_term {a b : ℝ} : a * Real.logb 2 b = (a * Real.log b) / Real.log 2 := by
  unfold Real.logb; ring

/-- Gibbs inequality. -/
theorem gibbs {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i ≤ 1) (supp : ∀ i, 0 < a i → 0 < b i) :
    ∑ i, a i * Real.log (b i) ≤ ∑ i, a i * Real.log (a i) := by
  have : ∀ i, a i * Real.log (b i) - a i * Real.log (a i) ≤ b i - a i := by
    intro i
    rcases (ha i).eq_or_lt with h | h
    · rw [← h]; simpa using hb i
    have hbi := supp i h
    have l := Real.log_le_sub_one_of_pos (div_pos hbi h)
    rw [Real.log_div hbi.ne' h.ne'] at l
    have := mul_le_mul_of_nonneg_left l h.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ h.ne'] at this
    exact this
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => this i)
  simp only [Finset.sum_sub_distrib] at s
  linarith

theorem gibbsb {ι : Type} [Fintype ι] (a : FinDist ι) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (sb : ∑ i, b i ≤ 1) (supp : ∀ i, 0 < a.prob i → 0 < b i) :
    entropy a ≤ -∑ i, a.prob i * Real.logb 2 (b i) := by
  unfold entropy
  refine neg_le_neg ?_
  simp only [logb_term, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (gibbs a.prob b a.nonneg hb a.sum_eq_one sb supp) (Real.log_nonneg one_le_two)

variable {α β : Type} [Fintype α] [Fintype β]

theorem le_fst (p : FinDist (α × β)) (x : α) (y : β) : p.prob (x, y) ≤ ∑ y, p.prob (x, y) :=
  Finset.single_le_sum (f := fun y => p.prob (x, y)) (fun _ _ => p.nonneg _) (Finset.mem_univ y)

theorem le_snd (p : FinDist (α × β)) (x : α) (y : β) : p.prob (x, y) ≤ ∑ x, p.prob (x, y) :=
  Finset.single_le_sum (f := fun x => p.prob (x, y)) (fun _ _ => p.nonneg _) (Finset.mem_univ x)

theorem sum_fst (p : FinDist (α × β)) (f : α → ℝ) : ∑ z : α × β, p.prob z * f z.1 = ∑ x, p.fst.prob x * f x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun x _ => by rw [FinDist.fst_prob, Finset.sum_mul])

theorem sum_snd (p : FinDist (α × β)) (f : β → ℝ) : ∑ z : α × β, p.prob z * f z.2 = ∑ y, p.snd.prob y * f y := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => by rw [FinDist.snd_prob, Finset.sum_mul])

theorem chain (p : FinDist (α × β)) : condEntropy p = entropy p - entropy p.snd := by
  unfold condEntropy entropy
  have term : ∀ x y, p.prob (x, y) * Real.logb 2 (p.prob (x, y) / p.snd.prob y)
      = p.prob (x, y) * Real.logb 2 (p.prob (x, y)) - p.prob (x, y) * Real.logb 2 (p.snd.prob y) := by
    intro x y
    rcases (p.nonneg (x, y)).eq_or_lt with h | h
    · rw [← h]; simp
    have : 0 < p.snd.prob y := lt_of_lt_of_le h (le_snd p x y)
    rw [Real.logb_div h.ne' this.ne', mul_sub]
  simp only [term, Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type, ← Fintype.sum_prod_type' (fun x y => p.prob (x, y) * Real.logb 2 (p.snd.prob y)),
    sum_snd p (fun y => Real.logb 2 (p.snd.prob y))]
  ring

theorem subadd (p : FinDist (α × β)) : entropy p ≤ entropy p.fst + entropy p.snd := by
  have pos : ∀ z : α × β, 0 < p.prob z → 0 < p.fst.prob z.1 ∧ 0 < p.snd.prob z.2 :=
    fun z h => ⟨lt_of_lt_of_le h (le_fst p z.1 z.2), lt_of_lt_of_le h (le_snd p z.1 z.2)⟩
  refine (gibbsb p (fun z => p.fst.prob z.1 * p.snd.prob z.2) (fun z => mul_nonneg (p.fst.nonneg _) (p.snd.nonneg _))
    (le_of_eq ((p.fst.prod p.snd).sum_eq_one)) (fun z h => mul_pos (pos z h).1 (pos z h).2)).trans (le_of_eq ?_)
  have t : ∀ z, p.prob z * Real.logb 2 (p.fst.prob z.1 * p.snd.prob z.2)
      = p.prob z * Real.logb 2 (p.fst.prob z.1) + p.prob z * Real.logb 2 (p.snd.prob z.2) := by
    intro z
    rcases (p.nonneg z).eq_or_lt with h | h
    · rw [← h]; simp
    rw [Real.logb_mul (pos z h).1.ne' (pos z h).2.ne', mul_add]
  simp only [t, Finset.sum_add_distrib]
  rw [sum_fst p (fun x => Real.logb 2 (p.fst.prob x)), sum_snd p (fun y => Real.logb 2 (p.snd.prob y))]
  unfold entropy
  ring

theorem formula {a b : Type} [Fintype a] [Fintype b] (r : FinDist a) (W : Channel a b) :
      mutualInfo (WiretapFeedback.jointLaw r W)
        = entropy (WiretapFeedback.jointLaw r W).snd - ∑ x, r.prob x * entropy (W x) := by
  classical
  classical
  have mi : ∀ {a b : Type} [Fintype a] [Fintype b] (q : WildeQIT.FinDist (a × b)),
      WildeQIT.mutualInfo q = WildeQIT.entropy q.fst + WildeQIT.entropy q.snd - WildeQIT.entropy q := by
    intro a b _ _ q
    unfold WildeQIT.mutualInfo
    rw [WCB.chain]; ring
  have form : ∀ {a b : Type} [Fintype a] [Fintype b] (r : WildeQIT.FinDist a) (W : WildeQIT.Channel a b),
      WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W)
        = WildeQIT.entropy (WiretapFeedback.jointLaw r W).snd - ∑ x, r.prob x * WildeQIT.entropy (W x) := by
    intro a b _ _ r W
    rw [mi]
    have f : WildeQIT.entropy (WiretapFeedback.jointLaw r W).fst = WildeQIT.entropy r := by
      unfold WildeQIT.entropy
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : (WiretapFeedback.jointLaw r W).fst.prob x = r.prob x := by
        show ∑ y, r.prob x * (W x).prob y = r.prob x
        rw [← Finset.mul_sum, (W x).sum_eq_one, mul_one]
      rw [this]
    have j : WildeQIT.entropy (WiretapFeedback.jointLaw r W) = WildeQIT.entropy r + ∑ x, r.prob x * WildeQIT.entropy (W x) := by
      unfold WildeQIT.entropy
      rw [Fintype.sum_prod_type]
      have each : ∀ x, ∑ y, (WiretapFeedback.jointLaw r W).prob (x, y) * Real.logb 2 ((WiretapFeedback.jointLaw r W).prob (x, y))
          = r.prob x * Real.logb 2 (r.prob x) - r.prob x * (-∑ y, (W x).prob y * Real.logb 2 ((W x).prob y)) := by
        intro x
        show ∑ y, (r.prob x * (W x).prob y) * Real.logb 2 (r.prob x * (W x).prob y) = _
        have t : ∀ y, (r.prob x * (W x).prob y) * Real.logb 2 (r.prob x * (W x).prob y)
            = (r.prob x * Real.logb 2 (r.prob x)) * (W x).prob y + r.prob x * ((W x).prob y * Real.logb 2 ((W x).prob y)) := by
          intro y
          rcases eq_or_ne (r.prob x) 0 with h | h
          · rw [h]; simp
          rcases eq_or_ne ((W x).prob y) 0 with h' | h'
          · rw [h']; simp
          rw [Real.logb_mul h h']; ring
        rw [Finset.sum_congr rfl (fun y _ => t y), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (W x).sum_eq_one]
        ring
      rw [Finset.sum_congr rfl (fun x _ => each x), Finset.sum_sub_distrib]
      ring
    rw [f, j]; ring
  have ub : ∀ {a b : Type} [Fintype a] [Fintype b] (r : WildeQIT.FinDist a) (W : WildeQIT.Channel a b),
      WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W) ≤ (Fintype.card b : ℝ) / Real.log 2 := by
    intro a b _ _ r W
    rw [form]
    have h0 : 0 ≤ ∑ x, r.prob x * WildeQIT.entropy (W x) := by
      refine Finset.sum_nonneg (fun x _ => mul_nonneg (r.nonneg x) ?_)
      unfold WildeQIT.entropy
      rw [neg_nonneg]
      exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((W x).nonneg y)
        (Real.logb_nonpos one_lt_two ((W x).nonneg y) ((W x).prob_le_one y)))
    have h1 : ∀ s : WildeQIT.FinDist b, WildeQIT.entropy s ≤ (Fintype.card b : ℝ) / Real.log 2 := by
      intro s
      unfold WildeQIT.entropy
      simp only [WCB.logb_term, ← Finset.sum_div]
      rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
      rw [← Finset.sum_neg_distrib]
      have : ∀ y, -(s.prob y * Real.log (s.prob y)) ≤ 1 := by
        intro y
        have a := Real.negMulLog_le_one_sub_self (s.nonneg y)
        rw [Real.negMulLog] at a
        have := s.nonneg y
        linarith
      refine (Finset.sum_le_sum (fun y _ => this y)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have := h1 (WiretapFeedback.jointLaw r W).snd
    linarith
  have bdd : ∀ {a b : Type} [Fintype a] [Fintype b] (W : WildeQIT.Channel a b),
      BddAbove (Set.range (fun r : WildeQIT.FinDist a => WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W))) := by
    intro a b _ _ W
    exact ⟨_, by rintro _ ⟨r, rfl⟩; exact ub r W⟩
  exact form r W

theorem ubound {a b : Type} [Fintype a] [Fintype b] (r : FinDist a) (W : Channel a b) :
      mutualInfo (WiretapFeedback.jointLaw r W) ≤ (Fintype.card b : ℝ) / Real.log 2 := by
  classical
  have mi : ∀ {a b : Type} [Fintype a] [Fintype b] (q : WildeQIT.FinDist (a × b)),
      WildeQIT.mutualInfo q = WildeQIT.entropy q.fst + WildeQIT.entropy q.snd - WildeQIT.entropy q := by
    intro a b _ _ q
    unfold WildeQIT.mutualInfo
    rw [WCB.chain]; ring
  have form : ∀ {a b : Type} [Fintype a] [Fintype b] (r : WildeQIT.FinDist a) (W : WildeQIT.Channel a b),
      WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W)
        = WildeQIT.entropy (WiretapFeedback.jointLaw r W).snd - ∑ x, r.prob x * WildeQIT.entropy (W x) := by
    intro a b _ _ r W
    rw [mi]
    have f : WildeQIT.entropy (WiretapFeedback.jointLaw r W).fst = WildeQIT.entropy r := by
      unfold WildeQIT.entropy
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : (WiretapFeedback.jointLaw r W).fst.prob x = r.prob x := by
        show ∑ y, r.prob x * (W x).prob y = r.prob x
        rw [← Finset.mul_sum, (W x).sum_eq_one, mul_one]
      rw [this]
    have j : WildeQIT.entropy (WiretapFeedback.jointLaw r W) = WildeQIT.entropy r + ∑ x, r.prob x * WildeQIT.entropy (W x) := by
      unfold WildeQIT.entropy
      rw [Fintype.sum_prod_type]
      have each : ∀ x, ∑ y, (WiretapFeedback.jointLaw r W).prob (x, y) * Real.logb 2 ((WiretapFeedback.jointLaw r W).prob (x, y))
          = r.prob x * Real.logb 2 (r.prob x) - r.prob x * (-∑ y, (W x).prob y * Real.logb 2 ((W x).prob y)) := by
        intro x
        show ∑ y, (r.prob x * (W x).prob y) * Real.logb 2 (r.prob x * (W x).prob y) = _
        have t : ∀ y, (r.prob x * (W x).prob y) * Real.logb 2 (r.prob x * (W x).prob y)
            = (r.prob x * Real.logb 2 (r.prob x)) * (W x).prob y + r.prob x * ((W x).prob y * Real.logb 2 ((W x).prob y)) := by
          intro y
          rcases eq_or_ne (r.prob x) 0 with h | h
          · rw [h]; simp
          rcases eq_or_ne ((W x).prob y) 0 with h' | h'
          · rw [h']; simp
          rw [Real.logb_mul h h']; ring
        rw [Finset.sum_congr rfl (fun y _ => t y), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (W x).sum_eq_one]
        ring
      rw [Finset.sum_congr rfl (fun x _ => each x), Finset.sum_sub_distrib]
      ring
    rw [f, j]; ring
  have ub : ∀ {a b : Type} [Fintype a] [Fintype b] (r : WildeQIT.FinDist a) (W : WildeQIT.Channel a b),
      WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W) ≤ (Fintype.card b : ℝ) / Real.log 2 := by
    intro a b _ _ r W
    rw [form]
    have h0 : 0 ≤ ∑ x, r.prob x * WildeQIT.entropy (W x) := by
      refine Finset.sum_nonneg (fun x _ => mul_nonneg (r.nonneg x) ?_)
      unfold WildeQIT.entropy
      rw [neg_nonneg]
      exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((W x).nonneg y)
        (Real.logb_nonpos one_lt_two ((W x).nonneg y) ((W x).prob_le_one y)))
    have h1 : ∀ s : WildeQIT.FinDist b, WildeQIT.entropy s ≤ (Fintype.card b : ℝ) / Real.log 2 := by
      intro s
      unfold WildeQIT.entropy
      simp only [WCB.logb_term, ← Finset.sum_div]
      rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
      rw [← Finset.sum_neg_distrib]
      have : ∀ y, -(s.prob y * Real.log (s.prob y)) ≤ 1 := by
        intro y
        have a := Real.negMulLog_le_one_sub_self (s.nonneg y)
        rw [Real.negMulLog] at a
        have := s.nonneg y
        linarith
      refine (Finset.sum_le_sum (fun y _ => this y)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have := h1 (WiretapFeedback.jointLaw r W).snd
    linarith
  have bdd : ∀ {a b : Type} [Fintype a] [Fintype b] (W : WildeQIT.Channel a b),
      BddAbove (Set.range (fun r : WildeQIT.FinDist a => WildeQIT.mutualInfo (WiretapFeedback.jointLaw r W))) := by
    intro a b _ _ W
    exact ⟨_, by rintro _ ⟨r, rfl⟩; exact ub r W⟩
  exact ub r W

end WCB

end

namespace WildeQIT.Wiretap

open WildeQIT

/-- **Theorem 13.1.2 (concavity of mutual information in the input density).**
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 13.1.2, (13.54),
p. 395: fix the conditional density `p_{Y|X}(y|x)`. Then `I(X; Y)` is concave in the marginal
density `p_X(x)`: `λ I(X₁; Y) + (1 − λ) I(X₂; Y) ≤ I(Z; Y)`, where `X₁` has density `p_{X₁}`,
`X₂` has density `p_{X₂}`, and `Z` has density `λ p_{X₁}(x) + (1 − λ) p_{X₂}(x)`, for `λ ∈ [0, 1]`.

Each mutual information is computed from the joint density `p(x) p_{Y|X}(y|x)` of the input and
the output of the fixed channel `N`; `q` is the mixture density of `Z`. -/
theorem _root_.solution {α β : Type} [Fintype α] [Fintype β] (N : Channel α β)
    (p₁ p₂ q : FinDist α) (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hq : ∀ x, q.prob x = lam * p₁.prob x + (1 - lam) * p₂.prob x) :
    lam * mutualInfo (WiretapFeedback.jointLaw p₁ N) + (1 - lam) * mutualInfo (WiretapFeedback.jointLaw p₂ N)
      ≤ mutualInfo (WiretapFeedback.jointLaw q N)  := by
  classical
  rw [WCB.formula, WCB.formula, WCB.formula]
  set o1 := (WiretapFeedback.jointLaw p₁ N).snd with ho1
  set o2 := (WiretapFeedback.jointLaw p₂ N).snd with ho2
  set o := (WiretapFeedback.jointLaw q N).snd with ho
  have mix : ∀ y, o.prob y = lam * o1.prob y + (1 - lam) * o2.prob y := by
    intro y
    show ∑ x, q.prob x * (N x).prob y = lam * (∑ x, p₁.prob x * (N x).prob y) + (1 - lam) * (∑ x, p₂.prob x * (N x).prob y)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by rw [hq]; ring)
  have cond : ∑ x, q.prob x * WildeQIT.entropy (N x)
      = lam * ∑ x, p₁.prob x * WildeQIT.entropy (N x) + (1 - lam) * ∑ x, p₂.prob x * WildeQIT.entropy (N x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by rw [hq]; ring)
  have part : ∀ (s : WildeQIT.FinDist β) (c : ℝ), 0 ≤ c → (∀ y, c * s.prob y ≤ o.prob y) →
      c * WildeQIT.entropy s ≤ c * (-∑ y, s.prob y * Real.logb 2 (o.prob y)) := by
    intro s c c0 hc
    rcases c0.eq_or_lt with h | h
    · rw [← h]; simp
    refine mul_le_mul_of_nonneg_left (WCB.gibbsb s o.prob o.nonneg o.sum_eq_one.le (fun y hy => ?_)) c0
    exact lt_of_lt_of_le (mul_pos h hy) (hc y)
  have a := part o1 lam hlam₀ (fun y => by
    rw [mix]; have := mul_nonneg (sub_nonneg.2 hlam₁) (o2.nonneg y); linarith)
  have b := part o2 (1 - lam) (sub_nonneg.2 hlam₁) (fun y => by
    rw [mix]; have := mul_nonneg hlam₀ (o1.nonneg y); linarith)
  have tot : lam * (-∑ y, o1.prob y * Real.logb 2 (o.prob y)) + (1 - lam) * (-∑ y, o2.prob y * Real.logb 2 (o.prob y))
      = WildeQIT.entropy o := by
    unfold WildeQIT.entropy
    rw [mul_neg, mul_neg, ← neg_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun y _ => by rw [mix y]; ring)
  rw [cond]
  linarith


end WildeQIT.Wiretap

