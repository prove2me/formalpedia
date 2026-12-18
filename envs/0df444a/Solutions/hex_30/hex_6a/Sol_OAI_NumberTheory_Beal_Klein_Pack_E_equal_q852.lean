-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.Pack.E.equal_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:36:21.735489+00:00
-- url     : https://prove2.me/submissions/8294ab4a-b3b9-4ed8-9588-1cd5337e45ec

import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalPackPositive
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

open Multiset

/-! ### Digit lemmas -/

private lemma digit_sum {B : ℕ} (k : ℕ) (s : Multiset ℕ) (hb : s.card < B) :
    digit B ((s.map (B ^ ·)).sum) k = s.count k := by
  have split (t : Multiset ℕ) : ∃ n u, t = replicate n 0 + map Nat.succ u := by
    induction t using Multiset.induction with
    | empty => exact ⟨0, 0, by simp⟩
    | cons i _ ih =>
      obtain ⟨n,u,rfl⟩ := ih
      cases i with
      | zero => exact ⟨n+1,u,by simp [replicate_succ]⟩
      | succ i => exact ⟨n,i ::ₘ u,by simp⟩
  unfold digit
  induction k generalizing s <;> obtain ⟨n,u,rfl⟩ := split s <;>
    simp only [card_add, card_replicate, card_map, map_add, map_replicate, pow_zero, map_map,
      Function.comp_def, pow_succ', sum_add, sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one,
      sum_map_mul_left, count_add] at *
  case zero =>
    simp [Nat.mod_eq_of_lt (show n < B by omega)]
  case succ k ih =>
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (show n < B by omega),
      zero_add, ih u (by omega), count_map_eq_count' _ _ Nat.succ_injective]
    simp [mem_replicate]

private lemma digit_below {B x k : ℕ} (h : x < B ^ k) : digit B x k = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

private lemma digit_region {B x k l u : ℕ} (hB : 0 < B)
    (hl : x % (B ^ l) = 0) (hu : x < B ^ u) (h : digit B x k ≠ 0) :
    l ≤ k ∧ k < u := by
  constructor
  · by_contra! hkl
    apply h
    have : x % (B ^ (k+1)) = 0 :=
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow B hkl).trans (Nat.dvd_of_mod_eq_zero hl))
    unfold digit
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, this, Nat.zero_div]
  · by_contra! hku
    exact h (digit_below (hu.trans_le (Nat.pow_le_pow_right hB hku)))

private lemma digitLE_ok {B n x y : ℕ}
    (h : digitLE B n x y = true) (k : ℕ) : digit B x k ≤ digit B y k := by
  unfold digitLE at h
  induction n generalizing x y k with
  | zero =>
    simp at h
    obtain ⟨hxy,hy⟩ := h
    cases k with
    | zero => simpa [digit, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (hxy.trans_lt hy)] using hxy
    | succ k =>
      have hx : x < B ^ k.succ :=
        (hxy.trans_lt hy).trans_le (Nat.le_self_pow (by omega) _)
      rw [digit_below hx]
      exact Nat.zero_le _
  | succ n ih =>
    simp at h
    rcases h with (rfl|rfl)|⟨ha,hb⟩
    · exact le_rfl
    · simp [digit]
    · rcases lt_or_ge k (2 ^ n) with hk|hk
      · have aux (t : ℕ) : digit B (t % B ^ (2 ^ n)) k = digit B t k := by
          unfold digit
          rw [← Nat.mod_mul_right_div_self, ← pow_succ,
            Nat.mod_mod_of_dvd _ (pow_dvd_pow B hk), pow_succ, Nat.mod_mul_right_div_self]
        simpa only [aux] using ih ha k
      · simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hk]
          using ih hb (k - 2 ^ n)

/-! ### Unsigned polynomials -/

private theorem P.val_eq (p : P) (f : ℕ → ℕ) : p.val f = p.eval f := by rfl

private lemma P.expand {R : Type} [CommSemiring R] (p : P) (f : ℕ → R) :
    p.eval f = (p.terms.map (fun m => (m.map f).prod)).sum := by
  unfold eval
  induction p <;> simp [terms, *, map_bind, sum_bind, sum_map_mul_left, sum_map_mul_right]

private lemma P.mass (p : P) : p.val (fun _ => 1) = p.terms.card := by
  simp [val_eq, expand]

private lemma P.digit_pack {B : ℕ} (p : P) (h : p.terms.card < B) (w : ℕ → ℕ) (k : ℕ) :
    digit B (p.pack B w) k = (p.terms.map (wt w)).count k := by
  have prod (m : Mono) : (m.map (fun i => B ^ w i)).prod = B ^ wt w m := by
    induction m using Multiset.induction <;> simp_all [wt, pow_add]
  rw [← digit_sum (B := B) _ _ (by simpa)]
  simp [pack, val_eq, expand, prod]

/-! ### Packing steps -/

private theorem Band.ok {b : Band} {p : P} {B : ℕ} (hb : p.terms.card < B)
    (h : b.check p B = true) {m : Mono} (hm : m ∈ p.terms) : b.fits (b.guess p B) m := by
  simp [check] at h
  apply digit_region (by omega) h.1 h.2
  rw [p.digit_pack hb]
  exact count_pos.mpr (mem_map_of_mem _ hm) |>.ne'

private lemma wt_if (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) (m : Mono) :
    wt (fun i => if p i then f i else 0) m = wt f (m.filter p) := by
  induction m using Multiset.induction with
  | empty => simp [wt]
  | cons i _ ih =>
    by_cases h : p i <;> simp_all [wt]

private lemma last_tail {ℓ k : ℕ} {x : Mono} (h : (last k).fits ℓ x)
    (i : ℕ) (hi : k ≤ i) : x.count i = 0 := by
  simp only [Band.fits, Band.lower, last, wt_if] at h
  simp [wt] at h
  exact count_eq_zero.mpr fun hx => (h i hx).not_ge hi

private lemma slot_info {ℓ n k : ℕ} {x : Mono} (h : ((Step.slot n).band k).fits ℓ x) :
    let r := wt ((Step.slot n).code k) x
    r ≤ n ∧ ∀ i, k ≤ i → i < k+n → (x.count i = 1 ∧ r = i-k+1 ∨ x.count i = 0 ∧ r ≠ i-k+1) := by
  simp only [Band.fits, Band.lower, Step.band, wt_if] at h
  simp [wt] at h
  unfold Step.code
  simp only [wt_if]
  generalize hs : x.filter (fun i => k ≤ i ∧ i < k+n) = s at *
  have aux (i : ℕ) (h₁ : k ≤ i) (h₂ : i < k+n) : x.count i = s.count i := by
    simp [← hs, h₁, h₂]
  rcases Nat.eq_zero_or_pos s.card with hz|hp
  · obtain rfl := card_eq_zero.mp hz
    simpa [wt] using aux
  · obtain ⟨j,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    have hj : k ≤ j ∧ j < k+n := (mem_filter.mp (show j ∈ _ by rw [hs]; simp)).2
    simp only [wt, map_singleton, sum_singleton]
    refine ⟨by omega, fun i h₁ h₂ => ?_⟩
    rw [aux i h₁ h₂, count_singleton]
    split <;> omega

private lemma place_width {n c ℓ k : ℕ} {taps : List ℕ} {x y : Mono}
    (prev : Agree k x y)
    (hx : ((Step.place n c taps).band k).fits ℓ x)
    (hy : ((Step.place n c taps).band k).fits ℓ y) :
    x.count k ≤ y.count k + n := by
  have add (f g : ℕ → ℕ) (m : Mono) :
      wt (fun i => f i + g i) m = wt f m + wt g m := by simp [wt]
  have same : x.filter (· < k) = y.filter (· < k) := by
    ext i; rw [count_filter,count_filter]
    split
    · exact prev _ ‹_›
    · rfl
  simp only [Step.band, Band.fits, add, wt_if, filter_eq, same] at hx hy
  simp only [wt, map_replicate, sum_replicate, smul_eq_mul] at hx hy
  by_contra! bad
  have := Nat.mul_le_mul_right c (show y.count k + (n+1) ≤ x.count k by omega)
  rw [add_mul, mul_comm (n+1)] at this
  omega

private lemma radix_inj {a b r t n : ℕ}
    (h : a + (n+1)*r = b + (n+1)*t)
    (h₁ : a ≤ b+n) (h₂ : b ≤ a+n) : a = b ∧ r = t := by
  have : r = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hrt | hrt <;>
      have := Nat.mul_le_mul_left (n+1) hrt <;>
      rw [Nat.mul_succ] at this <;> omega
  subst r; omega

private lemma Step.recover {s : Step} {ℓ k r t : ℕ} {x y : Mono} (prev : Agree k x y)
    (hx : (s.band k).fits ℓ x) (hy : (s.band k).fits ℓ y)
    (h : wt (s.code k) x + s.base*r = wt (s.code k) y + s.base*t) :
    Agree (k+s.len) x y ∧ r = t := by
  cases s with
  | place n c taps =>
    have wx := place_width prev hx hy
    have wy := place_width (fun i hi => (prev i hi).symm) hy hx
    unfold code at h
    simp only [wt_if, filter_eq] at h
    have hp : x.count k = y.count k ∧ r = t := by
      by_cases hn : n = 0
      · subst n
        simp [wt, base] at h
        omega
      · simp [wt, base, hn] at h
        exact radix_inj h wx wy
    refine ⟨fun i hi => ?_, hp.2⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
    · exact prev i lt
    · exact hp.1
  | slot n =>
    obtain ⟨bx, fx⟩ := slot_info hx
    obtain ⟨by', fy⟩ := slot_info hy
    simp only [base] at h
    obtain ⟨hw,hrt⟩ := radix_inj h (by omega) (by omega)
    refine ⟨fun i hi => ?_, hrt⟩
    rcases lt_or_ge i k with lt|ge
    · exact prev i lt
    · specialize fx i ge hi
      specialize fy i ge hi
      omega

private lemma encoding_inj {p : P} {B : ℕ} (hb : p.terms.card < B)
    {ss : List Step} {k : ℕ} (hv : verify p B ss k = true)
    {x y : Mono} (hx : x ∈ p.terms) (hy : y ∈ p.terms) (prev : Agree k x y)
    (h : wt (encoding ss k) x = wt (encoding ss k) y) : x = y := by
  induction ss generalizing k with
  | nil =>
    simp [verify] at hv
    ext i
    rcases lt_or_ge i k with lt|ge
    · exact prev i lt
    · rw [last_tail (Band.ok hb hv hx) i ge, last_tail (Band.ok hb hv hy) i ge]
  | cons s ss ih =>
    simp only [verify, Bool.and_eq_true] at hv
    have form (m : Mono) :
        wt (encoding (s :: ss) k) m = wt (s.code k) m +
          s.base * wt (encoding ss (k+s.len)) m := by
      rw [show encoding (s :: ss) k =
        (fun i => s.code k i + s.base * encoding ss (k+s.len) i)
          from funext fun i => by rw [encoding]]
      simp [wt, sum_map_mul_left]
    rw [form, form] at h
    obtain ⟨prev', h'⟩ := Step.recover prev (Band.ok hb hv.1 hx) (Band.ok hb hv.1 hy) h
    exact ih hv.2 prev' h'

/-! ### Soundness of the comparison -/

private lemma check_ok {plan : Plan} {mode : Option ℕ} {p q : P}
    (h : P.check plan mode p q = true) :
    p.terms ≤ q.terms ∧ (mode = none → p.terms = q.terms) := by
  simp only [P.check, Bool.and_eq_true, decide_eq_true_eq, P.mass] at h
  obtain ⟨⟨hb,hv⟩,hc⟩ := h
  let B := plan.base
  let w := encoding plan.steps 0
  let S := {m | m ∈ (P.add p q).terms}
  let g := Function.invFunOn (wt w) S
  have inj : Set.InjOn (wt w) S := fun _ hx _ hy =>
    encoding_inj hb hv hx hy (fun _ lt => (Nat.not_lt_zero _ lt).elim)

  have undo (r : P) (hr : ∀ m ∈ r.terms, m ∈ S) :
      (r.terms.map (wt w)).map g = r.terms := by
    rw [map_map]
    exact (map_congr rfl (g := id)
      (fun m hm => inj.leftInvOn_invFunOn (hr m hm))).trans (map_id _)
  rw [← undo p (fun m hm => by simp [S, P.terms, hm]),
    ← undo q (fun m hm => by simp [S, P.terms, hm])]
  rw [P.terms, card_add] at hb
  have hp : p.terms.card < B := by unfold B; omega
  have hq : q.terms.card < B := by unfold B; omega
  cases mode with
  | none =>
    have eqv : p.pack B w = q.pack B w := eq_of_beq hc
    have eqm : p.terms.map (wt w) = q.terms.map (wt w) := by
      ext
      rw [← p.digit_pack hp, ← q.digit_pack hq, eqv]
    rw [eqm]
    exact ⟨le_rfl, fun _ => rfl⟩
  | some fuel =>
    refine ⟨map_le_map (le_iff_count.mpr (fun k => ?_)), by simp⟩
    rw [← p.digit_pack hp, ← q.digit_pack hq]
    exact digitLE_ok (n := fuel) hc _

theorem P.equal (f : ℕ → ℝ) {plan : Plan} {p q : P}
    (h : P.check plan none p q = true) : p.eval f = q.eval f := by
  rw [p.expand, q.expand, (check_ok h).2 rfl]

end OAI.NumberTheory.Beal.Klein.Pack
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalPackSurd
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficients involving √108

To apply the unsigned packing test, normalize expressions over our quadratic
field to two differences of unsigned polynomials, divided by one common
denominator. Use direct recursors for kernel reduction.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

private theorem root_sq : root ^ 2 = 108 := Real.sq_sqrt (by norm_num)

attribute [local simp] Signed.eval_z Signed.eval_num Signed.eval_opposite
  Signed.eval_add Signed.eval_mul

namespace Frac

variable (x : ℕ → ℝ) (u v : Frac)

private theorem eval_num (n : ℕ) : (num n).eval x = n := by simp [num, eval]

private theorem eval_neg : u.neg.eval x = -u.eval x := by
  simp [neg, eval]
  ring

private theorem eval_add : (u.add v).eval x = u.eval x + v.eval x := by
  unfold add
  cases h : (u.d == v.d)
  case true =>
    simp [eval, eq_of_beq h]
    ring
  have hp : 0 < Nat.lcm (u.d+1) (v.d+1) := Nat.lcm_pos (by omega) (by omega)
  simp only [Bool.cond_false, eval, Signed.eval_add, Signed.eval_mul, Signed.eval_num,
    Nat.sub_add_cancel hp]
  rw [Nat.cast_div_charZero (Nat.dvd_lcm_left ..), Nat.cast_div_charZero (Nat.dvd_lcm_right ..)]
  field_simp
  ring

private theorem eval_mul : (u.mul v).eval x = u.eval x * v.eval x := by
  have hp : 0 < (u.d+1)*(v.d+1) := by positivity
  simp only [eval, mul, Signed.eval_add, Signed.eval_mul, Signed.eval_num, Nat.sub_add_cancel hp,
    Nat.cast_mul, div_mul_div_comm]
  congr 1
  push_cast
  linear_combination -(u.b.eval x) * v.b.eval x * root_sq

private theorem eval_pow (n : ℕ) : (u.pow n).eval x = u.eval x ^ n := by
  unfold pow
  induction n <;> simp [eval_num, eval_mul, pow_succ, *]

end Frac

namespace E

private lemma lit_eq (n : ℕ) : lit n = n := by unfold lit; split_ifs <;> simp_all

private theorem frac_ok (x : ℕ → ℝ) (u : E) :
    u.frac.eval x = u.eval x := by
  unfold frac eval
  induction u <;> simp only [Frac.eval_add, Frac.eval_neg, Frac.eval_num, lit_eq,
    Frac.eval_mul, Frac.eval_pow, sub_eq_add_neg, *]
  case var => simp [Frac.eval, Signed.eval, Signed.left, Signed.right, P.eval]
  case radical => simp [Frac.eval]
  case divN => simp [Frac.eval, div_eq_mul_inv]
  case divR =>
    have hr : root / 108 = root⁻¹ := by
      have hp : 0 < root := by unfold root; positivity
      field_simp
      linear_combination root_sq
    simp only [Frac.eval, Signed.eval_num, Signed.eval_z]
    push_cast
    rw [one_mul, zero_add, hr, ← div_eq_mul_inv]

/-- Equality by packing. -/
theorem equal_q852_oai (plan : Plan) (x : ℕ → ℝ) (u v : E)
    (h : check plan none u v = true) : u.eval x = v.eval x := by
  simp only [check, Bool.and_eq_true] at h
  apply sub_eq_zero.mp
  change (u.sub v).eval x = 0
  rw [← frac_ok, Frac.eval]
  simp only [Signed.eval, P.equal x h.1, P.equal x h.2]
  simp

end E
end OAI.NumberTheory.Beal.Klein.Pack
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.Pack.E.equal_q852_oai := @OAI.NumberTheory.Beal.Klein.Pack.E.equal_q852_oai
