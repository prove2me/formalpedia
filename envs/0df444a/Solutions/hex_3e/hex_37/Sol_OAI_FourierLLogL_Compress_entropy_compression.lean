-- Prove2me | solution 1 for OAI.FourierLLogL.Compress.entropy_compression
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T00:23:22.387558+00:00
-- url     : https://prove2.me/submissions/6c183d25-3184-4552-8502-726b39118470

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_16.hex_00.Def_OAIQ535FL000

section
-- module Solutions.OAIQ535FL.Compat
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Law
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Finite probability tools used in the compression and the dyadic model -/

open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL
universe u v w w'

namespace Law
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

protected lemma ext {P Q : Law α} (h : ∀ x, P x = Q x) : P = Q :=
  DFunLike.ext _ _ h

lemma mem_nonempty (P : Law α) : ∃ x, 0 < P x := by
  by_contra! hh
  have hi : ∑ x, P x ≤ 0 := Finset.sum_nonpos fun x _ => hh x
  rw [P.total] at hi; norm_num at hi

lemma Ex_add (P : Law α) (f g : α → ℝ) :
    P.Ex (fun x => f x + g x) = P.Ex f + P.Ex g := by
  simp_rw [Ex, mul_add, Finset.sum_add_distrib]

lemma Ex_neg (P : Law α) (f : α → ℝ) :
    P.Ex (fun x => -f x) = -P.Ex f := by
  simpa only [neg_one_mul] using Ex_lmul P f (-1)

lemma Ex_congr_mem (P : Law α) {f g : α → ℝ}
    (h : ∀ x, 0 < P x → f x = g x) : P.Ex f = P.Ex g :=
  le_antisymm (P.Ex_mono_mem fun x hx => (h x hx).le)
    (P.Ex_mono_mem fun x hx => (h x hx).ge)

lemma exists_le_Ex (P : Law α) (f : α → ℝ) : ∃ x, 0 < P x ∧ f x ≤ P.Ex f := by
  by_contra! hh
  obtain ⟨a,ha⟩ := P.mem_nonempty
  have H : P.Ex (fun _ => P.Ex f) < P.Ex f := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a,Finset.mem_univ _,?_⟩
    · obtain hP | hP := eq_or_lt_of_le (P.nonneg x)
      · rw [← hP,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hh x hP).le hP.le
    · exact mul_lt_mul_of_pos_left (hh a ha) ha
  rw [Ex_const] at H
  exact (lt_irrefl _ H)

lemma exists_Ex_le (P : Law α) (f : α → ℝ) : ∃ x, 0 < P x ∧ P.Ex f ≤ f x := by
  obtain ⟨x,hx,h⟩ := P.exists_le_Ex fun x => -f x
  exact ⟨x,hx, by simpa only [Ex_neg, neg_le_neg_iff] using h⟩

open scoped Classical

lemma prob_nonneg (P : Law α) (p : α → Prop) : 0 ≤ P.prob p :=
  Ex_nonneg P (fun x => by split_ifs <;> norm_num)

lemma mem_le_prob (P : Law α) {p : α → Prop} {x} (h : p x) : P x ≤ P.prob p := by
  rw [prob_eq]
  let f (x : α) := if p x then P x else 0
  have h' (x) : 0 ≤ f x := by unfold f; split_ifs with H; exact P.nonneg _; exact le_rfl
  change P x ≤ ∑ y, f y
  rw [show P x = f x from (ite_eq_left h).symm]
  exact Finset.single_le_sum (fun x _ => h' x) (Finset.mem_univ _)

lemma prob_pos_iff (P : Law α) (p : α → Prop) :
    0 < P.prob p ↔ ∃ x, p x ∧ 0 < P x := by
  constructor
  · intro ha
    by_contra! h
    rw [prob_eq] at ha
    refine (not_lt_of_ge (Finset.sum_nonpos fun x _ => ?_) ha)
    split_ifs with hh; exact h _ hh; exact le_rfl
  · rintro ⟨x,hx,h⟩; exact lt_of_lt_of_le h (mem_le_prob P hx)

lemma prob_single (P : Law α) (x : α) : P.prob (· = x) = P x := by simp [prob_eq]

lemma prob_compl (P : Law α) (p : α → Prop) : P.prob (fun x => ¬ p x) = 1 - P.prob p := by
  unfold prob
  calc
    _ = P.Ex (fun x => 1-(if p x then 1 else 0)) := by congr 1; funext x; split_ifs <;> simp_all
    _ = _ := by rw [Ex_sub (f:=fun _ => 1), Ex_const]

lemma ext_of_Ex {P Q : Law α} (h : ∀ f : α → ℝ, P.Ex f = Q.Ex f) : P = Q := by
  apply Law.ext; intro x
  have H := h (fun a => if a=x then 1 else 0)
  change P.prob (· = x) = Q.prob (· = x) at H
  simpa only [prob_single] using H

lemma point_apply (x y : α) [DecidableEq α] :
    point x y = (if y=x then 1 else 0) := by
  classical
  change (point x).val y = _
  by_cases h : y = x <;> simp [point, h]

@[simp] lemma Ex_point (x : α) (f : α → ℝ) : (point x).Ex f = f x := by
  simp [Ex, point_apply]


lemma through_apply (P : Law α) (k : α → Law β) (y) : P.through k y = P.Ex (fun x => k x y) := rfl

lemma Ex_through (P : Law α) (k : α → Law β) (f : β → ℝ) :
    (P.through k).Ex f = P.Ex (fun x => (k x).Ex f) := by
  rw [Ex]
  simp_rw [through_apply, ← Ex_mul, ← Ex_finset_sum]
  rfl

lemma withNext_apply (P : Law α) (k : α → Law β) (a : α) (b : β) :
    P.withNext k (a,b) = P a * k a b := rfl

lemma Ex_withNext (P : Law α) (k : α → Law β) (f : α × β → ℝ) :
    (P.withNext k).Ex f = P.Ex (fun x => (k x).Ex (fun y => f (x,y))) := by
  rw [Ex,Fintype.sum_prod_type]
  simp only [Ex, withNext_apply, mul_assoc, Finset.mul_sum]

lemma Ex_tensorP (P : Law α) (Q : Law β) (f : α × β → ℝ) :
    (P.tensorP Q).Ex f = P.Ex fun x => Q.Ex fun y => f (x,y) :=
  Ex_withNext _ _ _

lemma send_apply (P : Law α) (X : α → β) (y) : P.send X y = P.prob (fun x => X x = y) := by
  simp_rw [send, through_apply, point_apply, prob, eq_comm]

lemma Ex_send (P : Law α) (X : α → β) (f : β → ℝ) :
    (P.send X).Ex f = P.Ex fun x => f (X x) := by simp_rw [send, Ex_through, Ex_point]

lemma send_send (P : Law α) (X : α → β) (Y : β → γ) :
    (P.send X).send Y = P.send (fun x => Y (X x)) := by
  apply ext_of_Ex; intro f; simp_rw [Ex_send]

@[simp] lemma send_id (P : Law α) : P.send (fun x => x) = P := by
  apply ext_of_Ex; intro f; exact Ex_send _ _ _

lemma le_send (P : Law α) (X : α → β) (x) : P x ≤ P.send X (X x) := by
  rw [send_apply]; exact mem_le_prob P (p:=fun y => X y = X x) rfl

lemma send_pos (P : Law α) (X : α → β) {x} (h : 0 < P x) :
    0 < P.send X (X x) := lt_of_lt_of_le h (le_send P X x)

lemma send_pos_iff (P : Law α) (X : α → β) (y) :
    0 < P.send X y ↔ ∃ x, X x = y ∧ 0 < P x := by rw [send_apply]; apply prob_pos_iff

lemma send_congr_mem (P : Law α) {X Y : α → β} (h : ∀ x, 0 < P x → X x = Y x) :
    P.send X = P.send Y := by
  apply ext_of_Ex; intro f
  rw [Ex_send,Ex_send]
  exact Ex_congr_mem _ fun x hx => congrArg f (h x hx)

lemma send_fst_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).send Prod.fst = P := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_send,Ex_withNext,Ex_const]

lemma send_snd_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).send Prod.snd = P.through k := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_send,Ex_withNext,Ex_through]

lemma send_tensorP (P : Law α) (Q : Law β) (X : α → γ) (Y : β → η) :
    (P.tensorP Q).send (fun p => (X p.1, Y p.2)) = (P.send X).tensorP (Q.send Y) := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_tensorP, Ex_send, Ex_tensorP]

lemma send_fst_tensorP (P : Law α) (Q : Law β) :
    (P.tensorP Q).send Prod.fst = P := send_fst_withNext _ _

lemma condP_pos_apply (P : Law α) (p : α → Prop) [DecidablePred p]
    (hp : 0 < P.prob p) (x : α) :
    P.condP p x = (if p x then P x else 0) / P.prob p := by
  unfold condP
  rw [dite_eq_left hp]
  change @ite ℝ (p x) (Classical.propDecidable (p x)) (P x) 0 / P.prob p = _
  by_cases H : p x <;> simp [H]

lemma prob_mul_condP (P : Law α) (p : α → Prop) [DecidablePred p] (x : α) :
    P.prob p * P.condP p x = if p x then P x else 0 := by
  obtain H|H := eq_or_lt_of_le (P.prob_nonneg p)
  · rw [← H, zero_mul]
    split_ifs with h
    · exact (P.nonneg _).antisymm ((mem_le_prob P h).trans H.ge)
    · rfl
  · rw [condP_pos_apply P p H]
    field_simp

lemma condP_mem {P : Law α} {p : α → Prop} (hp : 0 < P.prob p) {x : α} :
    0 < P.condP p x ↔ p x ∧ 0 < P x := by
  rw [condP_pos_apply P _ hp, lt_div_iff₀ hp, zero_mul]
  split_ifs <;> simp_all

lemma prob_mul_Ex_condP (P : Law α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    P.prob p * (P.condP p).Ex f = P.Ex fun x => if p x then f x else 0 := by
  unfold Ex
  rw [Finset.mul_sum]
  simp only [← mul_assoc, prob_mul_condP, ite_mul, mul_ite, mul_zero, zero_mul]

lemma send_mul_after (P : Law α) (W : α → β) [DecidableEq β] (b : β) (x : α) :
    P.send W b * P.after W b x = if W x = b then P x else 0 := by
  rw [send_apply]
  exact prob_mul_condP _ _ _

lemma after_mem {P : Law α} {W : α → β} {b : β} (h : 0 < P.send W b) {x : α} :
    0 < P.after W b x ↔ W x = b ∧ 0 < P x :=
  condP_mem (by rwa [send_apply] at h)

lemma after_self_pos (P : Law α) (W : α → β) {x : α} (hx : 0 < P x) :
    0 < P.after W (W x) x := (after_mem (P.send_pos W hx)).mpr ⟨rfl,hx⟩

lemma after_Ex_sum (P : Law α) (W : α → β) (f : β → α → ℝ) :
    (P.send W).Ex (fun w => (P.after W w).Ex (f w)) =
      P.Ex fun x => f (W x) x := by
  unfold Ex
  simp_rw [Finset.mul_sum, ← mul_assoc, send_mul_after]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

lemma through_after (P : Law α) (W : α → β) :
    (P.send W).through (P.after W) = P := by
  apply ext_of_Ex
  intro f
  rw [Ex_through]
  exact P.after_Ex_sum W (fun _ => f)

lemma joint_after (P : Law α) (X : α → β) (W : α → γ) (x w) :
    P.send (fun a => (X a, W a)) (x,w) = P.send W w * ((P.after W w).send X x) := by
  rw [send_apply P, send_apply (after _ _ _)]
  simp_rw [prob_eq, Finset.mul_sum, mul_ite, mul_zero, send_mul_after]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

/-- All expectations agree iff the law agrees, so matching after a get operation can
be checked by its marginals. -/
lemma after_send_eq_of_send_pair_eq {P : Law α} {Q : Law η}
    {X : α → β} {W : α → γ} {Y : η → β} {V : η → γ}
    (h : P.send (fun a => (X a, W a)) = Q.send (fun a => (Y a, V a)))
    (w : γ) :
    (P.after W w).send X = (Q.after V w).send Y := by
  have H1 := congrArg (fun p : Law (β × γ) => p.send Prod.fst) h
  have H2 := congrArg (fun p : Law (β × γ) => p.send Prod.snd) h
  simp only [send_send] at H1 H2
  by_cases hh : 0 < P.send W w
  · apply Law.ext; intro x
    have he : P.send W w * (P.after W w).send X x =
        Q.send V w * (Q.after V w).send Y x := by rw [← joint_after, ← joint_after, h]
    rw [← H2] at he
    exact mul_left_cancel₀ hh.ne' he
  · have hh' : ¬ 0 < Q.send V w := by rwa [← H2]
    rw [send_apply] at hh hh'
    simp only [after, condP, dite_eq_right hh, dite_eq_right hh', H1]

lemma mixture_apply (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : α) :
    mixture P Q t h0 h1 x = t * P x + (1-t)*Q x := rfl

lemma mixture_Ex (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (f : α → ℝ) :
    (mixture P Q t h0 h1).Ex f = t * P.Ex f + (1-t) * Q.Ex f := by
  simp_rw [Ex,mixture_apply, add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

lemma le_one (P : Law α) (x : α) : P x ≤ 1 := by
  calc
    P x ≤ ∑ y, P y := Finset.single_le_sum (fun y _ => P.nonneg y) (Finset.mem_univ x)
    _ = 1 := P.total

lemma proportional_apply (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : 0 < ∑ x, w x) (x) :
    proportional w hw ht x = w x / ∑ y, w y := rfl

end Law
end FourierLLogL

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Entropy
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Finite conditional entropy -/
open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
universe u v w w'
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

open Real

lemma entropy_formula (P : Law α) : P.entropy = ∑ x, negMulLog (P x) := by
  simp only [entropy,crossE,Ex,negMulLog,mul_neg,neg_mul]

lemma entropy_nonneg (P : Law α) : 0 ≤ P.entropy := by
  rw [entropy_formula]
  exact Finset.sum_nonneg fun x _ => negMulLog_nonneg (P.nonneg _) (P.le_one _)

lemma dominated_refl (P : Law α) : P.dominated P := fun _ h => h

lemma entropy_le_cross_aux (P : Law α) (q : α → ℝ)
    (h0 : ∀ x, 0 ≤ q x) (ht : ∑ x, q x ≤ 1) (h : ∀ x, 0 < P x → 0 < q x) :
    P.entropy ≤ P.crossE q := by
  have H (x : α) :
      P x * (-log (P x)) - P x * (-log (q x)) ≤ q x - P x := by
    obtain heq|hp := eq_or_lt_of_le (P.nonneg x)
    · simpa [← heq] using h0 x
    have he := Real.log_le_sub_one_of_pos (div_pos (h x hp) hp)
    rw [log_div (h x hp).ne' hp.ne'] at he
    have HH := mul_le_mul_of_nonneg_right he hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at HH
    linarith
  have HH := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => H x)
  simp_rw [Finset.sum_sub_distrib, P.total] at HH
  unfold entropy crossE Ex; linarith

lemma kl_nonneg {P Q : Law α} (h : P.dominated Q) : 0 ≤ P.kl Q :=
  sub_nonneg.mpr (entropy_le_cross_aux P Q Q.nonneg Q.total.le h)

lemma entropy_uniform [Nonempty α] :
    (uniform α).entropy = log (Fintype.card α : ℝ) := by
  unfold entropy crossE
  simp_rw [uniform_apply, log_inv, neg_neg, Ex_const]

lemma entropy_le_log_card (P : Law α) :
    P.entropy ≤ log (Fintype.card α : ℝ) := by
  obtain ⟨x,_⟩ := P.mem_nonempty
  have : Nonempty α := ⟨x⟩
  have h : P.dominated (uniform α) := by intro x _; rw [uniform_apply]; positivity
  have hi := kl_nonneg h
  unfold kl crossE at hi
  simp_rw [uniform_apply, log_inv, neg_neg, Ex_const] at hi
  exact sub_nonneg.mp hi

lemma entropy_point (x : α) : (point x).entropy = 0 := by
  classical
  simp only [entropy, crossE, Ex_point, point_apply, ite_true, if_true, log_one, neg_zero]

lemma H_self (P : Law α) : P.H (fun x => x) = P.entropy := by rw [H,send_id]

lemma H_nonneg (P : Law α) (X : α → β) : 0 ≤ P.H X := entropy_nonneg _

lemma H_card (P : Law α) (X : α → β) : P.H X ≤ log (Fintype.card β : ℝ) :=
  entropy_le_log_card _

lemma H_log (P : Law α) (X : α → β) :
    P.H X = P.Ex (fun x => -log (P.send X (X x))) := by rw [H,entropy,crossE,Ex_send]

lemma H_congr_mem (P : Law α) {X Y : α → β} (h : ∀ x, 0 < P x → X x = Y x) :
    P.H X = P.H Y := congrArg entropy (P.send_congr_mem h)

lemma H_send (P : Law α) (X : α → β) (Y : β → γ) :
    (P.send X).H Y = P.H (fun x => Y (X x)) := by rw [H, H, send_send]

/-- If two observables induce the same partition, their entropies coincide. -/
lemma H_partition (P : Law α) {X : α → β} {Y : α → γ}
    (h : ∀ x y, X x = X y ↔ Y x = Y y) : P.H X = P.H Y := by
  have hh (x : α) : P.send X (X x) = P.send Y (Y x) := by
    rw [send_apply, send_apply]
    congr 1
    ext y; exact h _ _
  simp_rw [H_log, hh]

lemma H_pair_rev (P : Law α) (X : α → β) (W : α → γ) :
    P.H (fun a => (X a, W a)) = P.H (fun a => (W a, X a)) :=
  P.H_partition (fun x y => by simp [and_comm])

lemma H_constant (P : Law α) (b : β) : P.H (fun _ => b) = 0 := by
  have h : P.send (fun _ => b) = point b := by
    apply ext_of_Ex; intro f
    rw [Ex_send, Ex_point, Ex_const]
  rw [H,h,entropy_point]

lemma Hcond_constant (P : Law α) (X : α → β) (b : γ) :
    P.Hcond X (fun _ => b) = P.H X := by
  rw [Hcond,H_constant,sub_zero]
  exact P.H_partition (fun x y => by simp)

lemma Hcond_send (P : Law α) (X : α → β) (Y : β → γ) (W : β → η) :
    (P.send X).Hcond Y W = P.Hcond (fun x => Y (X x)) (fun x => W (X x)) := by
  unfold Hcond; rw [H_send, H_send]

lemma H_pair_chain (P : Law α) (X : α → β) (W : α → γ) :
    P.H (fun x => (X x,W x)) = P.H W + P.Hcond X W := by unfold Hcond; ring

lemma Hcond_log (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W = P.Ex (fun x => -log ((P.after W (W x)).send X (X x))) := by
  unfold Hcond
  simp_rw [H_log, ← Ex_sub]
  apply Ex_congr_mem
  intro x hx
  have h1 := send_pos P W hx
  have h2 := send_pos _ X (P.after_self_pos W hx)
  rw [joint_after, log_mul h1.ne' h2.ne']
  ring

lemma Hcond_after (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W = (P.send W).Ex fun w => (P.after W w).H X := by
  rw [Hcond_log]
  simp_rw [H_log]
  exact (P.after_Ex_sum W (fun w x => -log ((P.after W w).send X (X x)))).symm

lemma Hcond_nonneg (P : Law α) (X : α → β) (W : α → γ) :
    0 ≤ P.Hcond X W := by
  rw [Hcond_after]
  exact Ex_nonneg _ fun w => H_nonneg _ _

lemma Hcond_determined (P : Law α) {X : α → β} {W : α → γ}
    (h : ∀ x y, W x = W y → X x = X y) : P.Hcond X W = 0 :=
  sub_eq_zero.mpr (P.H_partition fun x y => by simp; exact fun hh => h x y hh)

lemma H_le_of_determined (P : Law α) {X : α → β} {W : α → γ}
    (h : ∀ x y, W x = W y → X x = X y) : P.H X ≤ P.H W := by
  have h1 := P.Hcond_nonneg W X
  have h2 := P.Hcond_determined h
  rw [Hcond,P.H_pair_rev] at h1; rw [Hcond] at h2; linarith

lemma Hcond_le_H (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W ≤ P.H X := by
  have H1 : P.H X = (P.send W).Ex fun w => ((P.after W w).send X).crossE (P.send X) := by
    rw [H_log]
    simp_rw [crossE,Ex_send]
    have hh := (P.after_Ex_sum W (fun _ x => -log ((P.send X) (X x)))).symm
    rwa [Ex_send] at hh

  rw [H1,Hcond_after]
  refine Ex_mono_mem _ ?_
  intro w hw
  apply entropy_le_cross_aux
  · exact (send P X).nonneg
  · exact (send P X).total.le
  intro x hx
  obtain ⟨a,rfl,ha⟩ := (send_pos_iff _ _ _).mp hx
  exact send_pos _ _ ((after_mem hw).mp ha).2

lemma H_associate (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.H (fun x => ((X x,Y x),Z x)) = P.H (fun x => (X x,(Y x,Z x))) :=
  P.H_partition (fun x y => by simp [and_assoc])

lemma Hcond_chain (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond (fun x => (X x,Y x)) Z =
      P.Hcond X (fun x => (Y x,Z x)) + P.Hcond Y Z := by
  unfold Hcond
  rw [H_associate]; ring

lemma Hcond_after_cond (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond X (fun x => (Y x,Z x)) = (P.send Z).Ex fun z => (P.after Z z).Hcond X Y := by
  have h := P.Hcond_chain X Y Z
  have h2 :
      (P.send Z).Ex (fun z => (P.after Z z).Hcond X Y) =
        P.Hcond (fun x => (X x,Y x)) Z - P.Hcond Y Z := by
    rw [Hcond_after, Hcond_after, ← Ex_sub]
    rfl
  linarith

/-- Conditioning reduces entropy. -/
lemma Hcond_refine (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond X (fun x => (Y x,Z x)) ≤ P.Hcond X Z := by
  rw [Hcond_after_cond, Hcond_after]
  exact Ex_mono _ fun _ => Hcond_le_H _ _ _

lemma Hcond_right_partition (P : Law α) (X : α → β) {Y : α → γ} {Z : α → η}
    (h : ∀ a b, Y a = Y b ↔ Z a = Z b) : P.Hcond X Y = P.Hcond X Z := by
  unfold Hcond
  rw [H_partition _ h]
  congr 1
  apply P.H_partition
  intro a b; simp [h]

lemma Hcond_antitone (P : Law α) (X : α → β) {Y : α → γ} {Z : α → η}
    (h : ∀ a b, Y a = Y b → Z a = Z b) : P.Hcond X Y ≤ P.Hcond X Z := by
  rw [Hcond_right_partition (Z:=fun x => (Y x,Z x)) P X (fun a b => by simp; exact h a b)]
  exact Hcond_refine P X _ _


lemma entropy_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).entropy = P.entropy + P.Ex (fun x => (k x).entropy) := by
  simp only [entropy_formula, Ex, Fintype.sum_prod_type, withNext_apply]
  simp_rw [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Law.total, one_mul]

lemma entropy_tensorP (P : Law α) (Q : Law β) :
    (P.tensorP Q).entropy = P.entropy + Q.entropy := by
  rw [tensorP, entropy_withNext, Ex_const]

lemma H_tensorP (P : Law α) (Q : Law β) (X : α → γ) (Y : β → η) :
    (P.tensorP Q).H (fun x => (X x.1,Y x.2)) = P.H X + Q.H Y := by
  unfold H; rw [send_tensorP, entropy_tensorP]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Comparison
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Comparison, data processing and Pinsker -/

open Function Filter Set
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u v w w'
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

lemma kl_ex (P Q : Law α) :
    P.kl Q = P.Ex (fun x => log (P x) - log (Q x)) := by
  unfold kl entropy crossE
  simp only [Ex_sub, Ex_neg]
  ring

lemma tv_nonneg (P Q : Law α) : 0 ≤ P.tv Q := by unfold tv; positivity

lemma tv_comm (P Q : Law α) : P.tv Q = Q.tv P := by unfold tv; simp_rw [abs_sub_comm (P _)]

lemma tv_common (P Q : Law α) :
    (∑ a, min (P a) (Q a)) = 1 - P.tv Q := by
  have H (a : α) : min (P a) (Q a) = (P a + Q a - |P a - Q a|)/2 := by grind
  simp_rw [H, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Law.total]
  unfold tv; ring

lemma tv_le_one (P Q : Law α) : P.tv Q ≤ 1 := by
  have hh : 0 ≤ ∑ a, min (P a) (Q a) :=
    Finset.sum_nonneg fun a _ => le_min (P.nonneg _) (Q.nonneg _)
  rw [tv_common] at hh; linarith

lemma tv_data_processing (P Q : Law α) (X : α → β) :
    (P.send X).tv (Q.send X) ≤ P.tv Q := by
  classical
  suffices H : (∑ y : β, |P.send X y - Q.send X y|) ≤ ∑ x : α, |P x-Q x| by
    unfold tv
    exact div_le_div_of_nonneg_right H (by norm_num)
  simp_rw [send_apply,prob_eq, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_eq_single (X x)] <;> intros <;> simp_all [eq_comm]

/-- Pinsker (only need numerical constant). Use log tangent inequality on square roots. -/
lemma tv_sq_le_kl {P Q : Law α} (h : P.dominated Q) :
    (P.tv Q)^2 ≤ P.kl Q := by
  let a (x) := √(P x)
  let b (x) := √(Q x)
  have ha (x : α) : (a x)^2 = P x := sq_sqrt (P.nonneg x)
  have hb (x : α) : (b x)^2 = Q x := sq_sqrt (Q.nonneg x)
  have hkl : ∑ x, (a x - b x)^2 ≤ P.kl Q := by
    have H (x : α) :
        (a x - b x)^2 ≤ P x * (log (P x)-log (Q x)) - P x + Q x := by
      obtain hx | hx := eq_or_lt_of_le (P.nonneg x)
      · have hh : a x = 0 := by simp only [a, ← hx,sqrt_zero]
        rw [hh, ← hx]; nlinarith [hb x]
      have hu : 0 < a x := sqrt_pos.mpr hx
      have hv : 0 < b x := sqrt_pos.mpr (h x hx)
      have hh := log_le_sub_one_of_pos (div_pos hv hu)
      rw [log_div hv.ne' hu.ne'] at hh
      have heq (c : ℝ) : log (c^2) = 2*log c := by rw [Real.log_pow]; norm_num
      have hg := mul_le_mul_of_nonneg_right hh (sq_nonneg (a x))
      have he : b x/a x * (a x)^2 = a x * b x := by field_simp
      rw [sub_mul, sub_mul, he] at hg
      rw [← ha x, ← hb x,heq,heq]
      nlinarith
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => H x)
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Law.total,sub_add_cancel] at hh
    rw [kl_ex]; exact hh
  have hab1 : (∑ x, (a x + b x)^2) ≤ 4 := by
    have H (x : α) : (a x+b x)^2 ≤ 2*P x+2*Q x := by
      rw [← ha x,← hb x]
      nlinarith [sq_nonneg (a x - b x)]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => H x)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Law.total] at hh
    linarith
  have hdiff (x : α) : |P x-Q x| = |a x - b x| * (a x+b x) := by
    rw [← ha x, ← hb x, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
    exact mul_comm _ _
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => |a x-b x|) (fun x => a x+b x)
  simp_rw [← hdiff,sq_abs] at hh
  have hi := mul_le_mul hkl hab1 (by positivity) (kl_nonneg h)
  unfold tv
  nlinarith [hh.trans hi]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Mixture
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Entropy of mixtures -/
open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u v w w'

variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

lemma send_withNext (P : Law α) (Q : α → Law β) (X : α → β → γ) :
    (P.withNext Q).send (fun (z : α × β) => (z.1, X z.1 z.2)) =
      P.withNext (fun i => (Q i).send (X i)) := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_withNext,Ex_send,Ex_withNext]

lemma H_withNext (P : Law α) (Q : α → Law β) (X : α → β → γ) :
    (P.withNext Q).H (fun (z : α × β) => (z.1, X z.1 z.2)) =
      P.entropy + P.Ex (fun i => (Q i).H (X i)) := by
  unfold H
  rw [send_withNext, entropy_withNext]

lemma Hcond_withNext (P : Law α) (Q : α → Law β) (X : α → β → γ) (W : α → β → η) :
    (P.withNext Q).Hcond (fun z => X z.1 z.2) (fun z => (z.1,W z.1 z.2)) =
      P.Ex fun i => (Q i).Hcond (X i) (W i) := by
  unfold Hcond
  let R := P.withNext Q
  have H : R.H (fun z => ((X z.1 z.2),z.1,W z.1 z.2)) =
      R.H (fun z => (z.1,X z.1 z.2,W z.1 z.2)) :=
    R.H_partition fun x y => by simp [and_left_comm]
  change R.H _ - R.H _ = _
  rw [H]
  unfold R
  rw [H_withNext P Q (fun i x => (X i x,W i x)), H_withNext P Q W,
    Ex_sub]; ring

lemma Hcond_withNext' (P : Law α) (Q : α → Law β) (X : α → β → γ) :
    (P.withNext Q).Hcond (fun z => X z.1 z.2) Prod.fst =
      P.Ex fun i => (Q i).H (X i) := by
  have h := Hcond_withNext P Q X (fun _ _ => ())
  rw [Hcond_right_partition _ _ (Z:=Prod.fst) (by simp)] at h
  simpa only [Hcond_constant] using h

lemma Hcond_through (P : Law α) (Q : α → Law β) (X : β → γ) (W : β → η) :
    P.Ex (fun a => (Q a).Hcond X W) ≤ (P.through Q).Hcond X W := by
  rw [← send_snd_withNext, Hcond_send,
    ← Hcond_withNext P Q (fun _ => X) (fun _ => W)]
  exact Hcond_refine _ _ Prod.fst _

lemma H_through_ge (P : Law α) (Q : α → Law β) (X : β → γ) :
    P.Ex (fun a => (Q a).H X) ≤ (P.through Q).H X := by
  rw [← send_snd_withNext, H_send,
    ← Hcond_withNext' P Q (fun _ => X)]
  exact Hcond_le_H _ _ _

lemma H_through_le (P : Law α) (Q : α → Law β) (X : β → γ) :
    (P.through Q).H X ≤ P.entropy + P.Ex (fun a => (Q a).H X) := by
  rw [← H_withNext P Q (fun _ => X), ← send_snd_withNext, H_send]
  exact H_le_of_determined _ (by simp)


lemma coinP_Ex (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (f : Bool → ℝ) :
    (coinP t h0 h1).Ex f = t*f true+(1-t)*f false := by
  rw [coinP, mixture_Ex, Ex_point, Ex_point]

lemma coinP_entropy (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (coinP t h0 h1).entropy ≤ log 2 := by simpa using entropy_le_log_card (coinP t h0 h1)

lemma mixture_eq_through (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    mixture P Q t h0 h1 = (coinP t h0 h1).through (fun b => if b then P else Q) := by
  apply ext_of_Ex; intro f
  rw [Ex_through,mixture_Ex,coinP_Ex]
  rfl

lemma H_mixture_ge (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (X : α → β) :
    t*(P.H X)+(1-t)*(Q.H X) ≤ (mixture P Q t h0 h1).H X := by
  rw [mixture_eq_through]
  have h := H_through_ge (coinP t h0 h1) (fun b => if b then P else Q) X
  rwa [coinP_Ex] at h

lemma Hcond_mixture_ge (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (X : α → β) (W : α → γ) :
    t*(P.Hcond X W)+(1-t)*(Q.Hcond X W) ≤ (mixture P Q t h0 h1).Hcond X W := by
  rw [mixture_eq_through]
  have h := Hcond_through (coinP t h0 h1) (fun b => if b then P else Q) X W
  rwa [coinP_Ex] at h

lemma entropy_mixture_le (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (mixture P Q t h0 h1).entropy ≤ log 2 + (t*P.entropy+(1-t)*Q.entropy) := by
  rw [mixture_eq_through, ← H_self]
  let C := coinP t h0 h1
  let f (b : Bool) := if b then P else Q
  refine (H_through_le C f (fun x => x)).trans ?_
  dsimp only [C]
  rw [coinP_Ex]
  simp only [f, H_self] <;> norm_num
  exact coinP_entropy _ _ _

lemma entropy_mixture_ge (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t*P.entropy+(1-t)*Q.entropy ≤ (mixture P Q t h0 h1).entropy := by
  simpa only [H_self] using H_mixture_ge P Q t h0 h1 (fun x => x)

/-- Support version of the entropy bound. -/
lemma entropy_le_log_size (P : Law α) (s : Finset α)
    (h : ∀ x, 0 < P x → x ∈ s) : P.entropy ≤ log (s.card : ℝ) := by
  classical
  let q (x : α) := if x ∈ s then (s.card:ℝ)⁻¹ else 0
  have hs : 0 < (s.card:ℝ) := by
    obtain ⟨x,hx⟩ := P.mem_nonempty
    exact_mod_cast (Finset.card_pos.mpr ⟨x,h x hx⟩)
  have H : P.entropy ≤ P.crossE q := by
    apply entropy_le_cross_aux
    · intro x; dsimp only [q]; split_ifs <;> positivity
    · rw [← Finset.sum_subset (Finset.subset_univ s) (by intros i _ hi; simp [q,hi])]
      rw [Finset.sum_congr rfl (fun x (hx : x ∈ s) => ite_eq_left hx : ∀ x ∈ s, q x = (s.card:ℝ)⁻¹)]
      simp [ne_of_gt hs]
    · intro x hx
      dsimp only [q]; rw [ite_eq_left (h x hx)]; positivity
  refine H.trans (le_of_eq ?_)
  unfold crossE
  calc
    _ = P.Ex (fun _ => log (s.card:ℝ)) := P.Ex_congr_mem fun x hx => by
      simp only [q, ite_eq_left (h x hx), log_inv, neg_neg]
    _ = _ := P.Ex_const _

/-- Entropy modulus sufficient for the replacement by independent letters. -/
theorem entropy_le_of_tv (P Q : Law α) (s : Finset α)
    (h : ∀ x, 0 < P x → x ∈ s) :
    P.entropy ≤ Q.entropy + (log 2 + P.tv Q * log (s.card:ℝ)) := by
  let t := P.tv Q
  have h0 : 0 ≤ t := tv_nonneg _ _
  have h1 : t ≤ 1 := tv_le_one _ _
  let a (x : α) := min (P x) (Q x)
  have ht : ∑ x, a x = 1-t := P.tv_common Q
  have ha (x : α) : 0 ≤ a x := le_min (P.nonneg x) (Q.nonneg x)
  have hpl (x : α) : 0 ≤ P x - a x := sub_nonneg.mpr (min_le_left _ _)
  have hql (x : α) : 0 ≤ Q x - a x := sub_nonneg.mpr (min_le_right _ _)
  have hps : ∑ x, (P x - a x) = t := by rw [Finset.sum_sub_distrib, P.total, ht]; ring
  have hqs : ∑ x, (Q x - a x) = t := by rw [Finset.sum_sub_distrib, Q.total, ht]; ring
  have hg : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  change _ ≤ _+(log 2+t*_)
  obtain ht0|ht0 := eq_or_lt_of_le h0
  · have H : P = Q := by
      apply Law.ext; intro x
      have h1 := Finset.single_le_sum (f:=fun x => P x-a x) (fun y _ => hpl y) (Finset.mem_univ x)
      have h2 := Finset.single_le_sum (f:=fun x => Q x-a x) (fun y _ => hql y) (Finset.mem_univ x)
      linarith [hpl x,hql x]
    rw [← ht0, H,zero_mul]; linarith
  obtain ht1|ht1 := eq_or_lt_of_le h1
  · rw [ht1, one_mul]; linarith [entropy_le_log_size P s h, Q.entropy_nonneg]
  have hb := proportional_apply a ha (ht.symm ▸ sub_pos.mpr ht1)
  let R := proportional a ha (by linarith)
  let U := proportional _ hpl (by linarith)
  let V := proportional _ hql (by linarith)
  have hP : P = mixture U R t h0 h1 := by
    apply Law.ext; intro x
    rw [mixture_apply]
    dsimp only [R,U]; rw [proportional_apply, proportional_apply, ht,hps]
    field_simp
    ring

  have hQ : Q = mixture V R t h0 h1 := by
    apply Law.ext; intro x
    rw [mixture_apply]
    dsimp only [R,V]; rw [proportional_apply, proportional_apply, ht,hqs]
    field_simp
    ring
  have hU : U.entropy ≤ log (s.card:ℝ) := entropy_le_log_size U s fun x hx => by
    apply h
    rw [hP,mixture_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos ht0 hx)
      (mul_nonneg (sub_nonneg.mpr h1) (R.nonneg x))
  have Hu := entropy_mixture_le U R t h0 h1
  have Hv := entropy_mixture_ge V R t h0 h1
  rw [hP, hQ]
  nlinarith [V.entropy_nonneg]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Alternative
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Finite-dimensional separation for laws -/
open Set Function Filter
open scoped BigOperators

noncomputable section
namespace OAI

namespace FourierLLogL.Law
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} [Fintype α] [Fintype β] [Fintype γ]

lemma continuous_pdf (a : α) : Continuous (fun P : Law α => P a) :=
  (continuous_apply a).comp continuous_subtype_val

lemma continuous_entropy : Continuous (fun P : Law α => P.entropy) := by
  simp only [entropy_formula]
  exact continuous_finsetSum _ fun x _ => Real.continuous_negMulLog.comp (continuous_pdf _)

lemma continuous_Ex (f : α → ℝ) : Continuous (fun P : Law α => P.Ex f) :=
  continuous_finsetSum _ fun a _ => (continuous_pdf a).mul continuous_const

lemma continuous_prob (p : α → Prop) : Continuous (fun P : Law α => P.prob p) :=
  continuous_Ex _

lemma continuous_send_pdf (X : α → β) (b : β) : Continuous (fun P : Law α => P.send X b) := by
  simp_rw [send_apply]; exact continuous_prob _

lemma continuous_send (X : α → β) : Continuous (fun P : Law α => P.send X) := by
  refine Continuous.subtype_mk (p:=(fun f : β → ℝ => (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1)) ?_ _
  exact continuous_pi (fun x => continuous_send_pdf X x)

lemma continuous_H (X : α → β) : Continuous (fun P : Law α => P.H X) :=
  continuous_entropy.comp (continuous_send X)

lemma continuous_Hcond (X : α → β) (Z : α → γ) : Continuous (fun P : Law α => P.Hcond X Z) :=
  (continuous_H _).sub (continuous_H _)

/-- Convex minimization over finite distributions with a linear constraint g=0:
    if any dual objective (arbitrary multipliers) is at most C somewhere,
    there is a constrained law with value at most C. -/
lemma primal_feasible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Law α → ℝ) (hf : Continuous f)
    (g : Law α → E) (hg : Continuous g)
    (hfc : ∀ P Q t h0 h1, f (mixture P Q t h0 h1) ≤ t*f P+(1-t)*f Q)
    (hgc : ∀ P Q t h0 h1, g (mixture P Q t h0 h1) = t • g P+(1-t) • g Q)
    (hP : ∃ P, g P = 0)
    (C : ℝ) (hC : ∀ L : E →L[ℝ] ℝ, ∃ P, f P + L (g P) ≤ C) :
    ∃ P, f P ≤ C ∧ g P = 0 := by
  classical
  let K : Set (E×ℝ) := {x | ∃ P, g P = x.1 ∧ f P ≤ x.2}
  let S : Set ((Law α)×(E×ℝ)) := {z | g z.1 = z.2.1} ∩ {z | f z.1 ≤ z.2.2}
  have hK : K = Prod.snd '' S := by
    ext
    simp [K,S]
  have hs : IsClosed S :=
    (isClosed_eq (hg.comp continuous_fst) continuous_snd.fst).inter
      (isClosed_le (hf.comp continuous_fst) continuous_snd.snd)
  have hkc : IsClosed K := hK ▸ isClosedMap_snd_of_compactSpace _ hs
  have hkv : Convex ℝ K := by
    rintro x ⟨P,h1,h2⟩ y ⟨Q,h3,h4⟩ a b ha hb hab
    have ha' : a ≤ 1 := by linarith
    refine ⟨mixture P Q a ha ha',?_ ,?_⟩
    · rw [hgc,h1,h3,show 1-a=b by linarith]
      rfl
    · change _ ≤ a*x.2+b*y.2
      exact (hfc P Q a ha ha').trans (by rw [show 1-a=b by linarith]; gcongr)
  suffices H : (0,C) ∈ K by
    obtain ⟨P,hp,hq⟩ := H; exact ⟨P,hq,hp⟩
  by_contra hk
  obtain ⟨L,r,ha,hb⟩ := geometric_hahn_banach_point_closed hkv hkc hk
  let l := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let m := L (0,1)
  have hl (x : E) (t : ℝ) : L (x,t) = l x + t*m := by
    have heq : (x,t) = (x,(0:ℝ))+t • ((0:E),(1:ℝ)) := by simp
    rw [heq,map_add,map_smul]; rfl
  have hA : C*m < r := by simpa [hl] using ha
  have hB (P : Law α) : r < l (g P) + f P*m := hl _ _ ▸ hb (g P,f P) ⟨P,rfl,le_refl _⟩
  obtain ⟨P,hgp⟩ := hP
  have hc : C < f P := lt_of_not_ge (fun hh => hk ⟨P,hgp,hh⟩)
  have hm : 0 < m := by
    have hh := hB P
    rw [hgp,map_zero] at hh
    nlinarith
  obtain ⟨Q,hQ⟩ := hC (m⁻¹ • l)
  change f Q + m⁻¹ * l (g Q) ≤ C at hQ
  have HH := mul_le_mul_of_nonneg_right hQ hm.le
  rw [add_mul, mul_comm (m⁻¹ * _), ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul] at HH
  linarith [hB Q]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Independent
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Product laws -/
open Set Function Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u u' v v' w w'
variable {ι : Type u} {τ : Type u'} {α : Type v} {β : Type v'} {γ : Type w} {η : Type w'}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

lemma pack_apply (P : ι → Law α) (x : ι → α) :
    pack P x = ∏ i, P i (x i) := rfl

lemma pack_pos (P : ι → Law α) (x : ι → α) :
    0 < pack P x ↔ ∀ i, 0 < P i (x i) := by
  rw [pack_apply]
  constructor
  · intro h i
    obtain hx|hx := eq_or_lt_of_le ((P i).nonneg (x i))
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) hx.symm] at h
      exact (lt_irrefl _ h).elim
    · exact hx
  · exact fun h => Finset.prod_pos fun i _ => h i

lemma pack_Ex_prod (P : ι → Law α) (f : ι → α → ℝ) :
    (pack P).Ex (fun x => ∏ i, f i (x i)) = ∏ i, (P i).Ex (f i) := by
  simp_rw [Ex, pack_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => P i x * f i x)).symm

lemma ext_by_products {P Q : Law (ι → α)}
    (h : ∀ f : ι → α → ℝ, P.Ex (fun x => ∏ i, f i (x i)) = Q.Ex fun x => ∏ i, f i (x i)) :
    P = Q := by
  classical
  apply Law.ext
  intro x
  let f i (a : α) : ℝ := if a = x i then 1 else 0
  have heq (y : ι → α) : (∏ i, f i (y i)) = if y = x then 1 else 0 := by
    split_ifs with H
    · subst y; simp [f]
    · have : ∃ i, y i ≠ x i := by contrapose! H; exact funext H
      obtain ⟨i,hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have HH := h f
  simp_rw [heq] at HH
  simpa [Ex, mul_ite] using HH

lemma sendPack (P : ι → Law α) (X : ι → α → β) :
    (pack P).send (fun x i => X i (x i)) = pack (fun i => (P i).send (X i)) := by
  apply ext_by_products; intro f
  rw [Ex_send,pack_Ex_prod]
  have h := pack_Ex_prod P (fun i a => f i (X i a))
  simp_rw [Ex_send]
  exact h

lemma marginalPack (P : ι → Law α) (i : ι) :
    (pack P).send (fun x => x i) = P i := by
  apply ext_of_Ex; intro f
  let F (j : ι) := if j=i then f else fun _ : α => (1:ℝ)
  have h := pack_Ex_prod P F
  have h1 (x : ι → α) : (∏ j, F j (x j)) = f (x i) := by
    rw [Finset.prod_eq_single i] <;> intros <;> simp_all [F]
  have h2 : (∏ j, (P j).Ex (F j)) = (P i).Ex f := by
    rw [Finset.prod_eq_single i] <;> intros <;> simp_all [F, Ex_const]
  rw [Ex_send]; simp_rw [h1,h2] at h; exact h

lemma Ex_pack_proj (P : ι → Law α) (i : ι) (f : α → ℝ) :
    (pack P).Ex (fun x => f (x i)) = (P i).Ex f := by
  rw [← Ex_send (pack P) (fun x => x i), marginalPack]

lemma sendPack_embedding (P : ι → Law α) (s : τ → ι) (hs : Injective s) :
    (pack P).send (fun x i => x (s i)) = pack (fun i => P (s i)) := by
  classical
  apply ext_by_products; intro f
  let F := extend s f (fun _ _ => 1)
  have h1 (i : τ) : F (s i) = f i := hs.extend_apply _ _ _
  have h2 (i : ι) (hi : i ∉ range s) : F i = fun _ => 1 :=
    extend_apply' _ _ _ hi
  have H (a : ι → ℝ) (h : ∀ i, i ∉ range s → a i = 1) :
      ∏ i, a i = ∏ i, a (s i) := by
    rw [← Finset.prod_image hs.injOn]
    apply (Finset.prod_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi; apply h; simpa using hi
  have h3 (x : ι → α) :
      (∏ i, F i (x i)) = ∏ i, f i (x (s i)) := by
    rw [H]; simp_rw [h1]; intro i hi; rw [h2 i hi]
  have h4 :
      (∏ i, (P i).Ex (F i)) = ∏ i, (P (s i)).Ex (f i) := by
    rw [H]; simp_rw [h1]; intro i hi; rw [h2 i hi, Ex_const]
  have h := pack_Ex_prod P F
  rw [Ex_send,pack_Ex_prod]; simp_rw [h3,h4] at h; exact h

lemma crossE_pack {P : Law (ι → α)} {Q : ι → Law α}
    (h : P.dominated (pack Q)) :
    P.crossE (pack Q) = ∑ i, (P.send (fun x => x i)).crossE (Q i) := by
  have hh (x) (hx : 0 < P x) : -log (pack Q x) = ∑ i, -log (Q i (x i)) := by
    rw [pack_apply, log_prod, Finset.sum_neg_distrib]
    intro i _
    exact ((pack_pos Q x).mp (h x hx) i).ne'
  unfold crossE
  have hi : P.Ex (fun x => -log (pack Q x)) =
      P.Ex fun x => ∑ i, -log (Q i (x i)) := P.Ex_congr_mem hh
  rw [hi, Ex_finset_sum]
  simp_rw [Ex_send]

lemma pack_kl {P Q : ι → Law α} (h : ∀ i, (P i).dominated (Q i)) :
    (pack P).kl (pack Q) = ∑ i, (P i).kl (Q i) := by
  have h1 : (pack P).dominated (pack Q) := fun x hx =>
    (pack_pos Q _).mpr fun i => h i _ ((pack_pos _ _).mp hx i)
  simp only [kl,entropy,crossE_pack h1,crossE_pack (dominated_refl (pack P)),marginalPack]
  rw [Finset.sum_sub_distrib]

lemma entropy_pack (P : ι → Law α) : (pack P).entropy = ∑ i, (P i).entropy := by
  rw [entropy,crossE_pack (dominated_refl (pack P))]
  simp only [marginalPack, entropy]

lemma entropy_coord_bound (P : Law (ι → α)) :
    P.entropy ≤ ∑ i, P.H (fun x => x i) := by
  let Q i := P.send (fun x => x i)
  have hh : P.dominated (pack Q) := fun x hx => (pack_pos Q _).mpr fun i => P.send_pos _ hx
  refine le_trans (b:=P.crossE (pack Q)) (sub_nonneg.mp (kl_nonneg hh)) ?_
  rw [crossE_pack hh]
  exact le_refl _

lemma H_vec_le (P : Law α) (X : α → ι → β) :
    P.H X ≤ ∑ i, P.H (fun x => X x i) := by
  have h := entropy_coord_bound (P.send X)
  simp only [H_send] at h; exact h

lemma Hcond_vec_le (P : Law α) (X : α → ι → β) (W : α → γ) :
    P.Hcond X W ≤ ∑ i, P.Hcond (fun x => X x i) W := by
  simp_rw [Hcond_after, ← Ex_finset_sum]
  exact Ex_mono _ fun _ => H_vec_le _ _

lemma H_vec_pack (P : ι → Law α) (X : ι → α → β) :
    (pack P).H (fun x i => X i (x i)) = ∑ i, (P i).H (X i) := by
  unfold H
  rw [sendPack P X, entropy_pack]

lemma Hcond_vec_pack (P : ι → Law α) (X : ι → α → β) (W : ι → α → γ) :
    (pack P).Hcond (fun x i => X i (x i)) (fun x i => W i (x i)) =
      ∑ i, (P i).Hcond (X i) (W i) := by
  unfold Hcond
  let Y i x := (X i x,W i x)
  have Heq :
      (pack P).H (fun x => ((fun i => X i (x i)),(fun i => W i (x i)))) =
      (pack P).H (fun x i => Y i (x i)) := by
    refine H_partition _ fun x y => ?_
    simp only [Y, Prod.mk.injEq, funext_iff, forall_and]
  rw [Heq,H_vec_pack P Y,H_vec_pack P W,Finset.sum_sub_distrib]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Cost
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Noisy sum entropy cost -/

open Set Function Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Compress
open Real Law

variable {ι τ κ α Ω Ω' A G : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
variable [Fintype α] [Fintype Ω] [Fintype Ω'] [Fintype A] [Fintype G] [AddCommGroup G]

lemma bill_send (tag : α → G) (c : G → ℝ) (q : Law α)
    (P : Law Ω) (X : Ω' → ι → α) (U : Ω' → G) (W : Ω → Ω') :
    bill tag c q (P.send W) X U = bill tag c q P (fun x => X (W x)) (fun x => U (W x)) := by
  unfold bill; simp_rw [Hcond_send,Ex_send]; rfl

lemma bill_mixture_le (tag : α → G) (c : G → ℝ) (q : Law α)
    (P Q : Law Ω) (X : Ω → ι → α) (U : Ω → G) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    bill tag c q (mixture P Q t h0 h1) X U ≤
      t*bill tag c q P X U + (1-t)*bill tag c q Q X U := by
  unfold bill
  simp_rw [mixture_Ex,Finset.sum_add_distrib, ← Finset.mul_sum]
  have H := Hcond_mixture_ge P Q t h0 h1 X (ans tag X U)
  linarith

lemma bill_cont (tag : α → G) (c : G → ℝ) (q : Law α)
    (X : Ω → ι → α) (U : Ω → G) :
    Continuous (fun P : Law Ω => bill tag c q P X U) :=
  ((continuous_finsetSum _ fun _ _ => continuous_Ex _).sub (continuous_Hcond _ _)).add
    (continuous_Ex _)

lemma bill_through_le (tag : α → G) (c : G → ℝ) (q : Law α)
    (P : Law Ω) (X : Ω' → ι → α) (U : Ω' → G) (Q : Ω → Law Ω') :
    bill tag c q (P.through Q) X U ≤ P.Ex (fun a => bill tag c q (Q a) X U) := by
  unfold bill
  simp_rw [Ex_add,Ex_sub,Ex_through, ← Ex_finset_sum]
  linarith [Hcond_through P Q X (ans tag X U)]

lemma covered_pack {P : Law Ω} {X : Ω → ι → α} {q : Law α} (h : covered P X q) :
    (P.send X).dominated (pack (fun _ => q)) := by
  intro x hx
  obtain ⟨a,rfl,ha⟩ := (send_pos_iff _ _ _).mp hx
  exact (pack_pos _ _).mpr (h a ha)

lemma sum_crosspack {P : Law Ω} {X : Ω → ι → α} {q : Law α} (h : covered P X q) :
    (P.send X).crossE (pack (fun _ => q)) = ∑ i, P.Ex fun a => -log (q (X a i)) := by
  rw [crossE_pack (covered_pack h)]
  simp_rw [crossE,Ex_send]

lemma kl_le_bill {P : Law Ω} {X : Ω → ι → α} {q : Law α} (h : covered P X q)
    (tag : α → G) (c : G → ℝ) (_hc : ∀ x, 0 ≤ c x) (U : Ω → G) :
    (P.send X).kl (pack (fun _ => q)) + P.Ex (fun a => c (U a)) ≤ bill tag c q P X U := by
  unfold bill kl
  rw [sum_crosspack h]
  exact add_le_add_left (sub_le_sub_left (Hcond_le_H P X _) _) _

lemma bill_nonneg {P : Law Ω} {X : Ω → ι → α} {q : Law α} (h : covered P X q)
    (tag : α → G) (c : G → ℝ) (hc : ∀ x, 0 ≤ c x) (U : Ω → G) :
    0 ≤ bill tag c q P X U := le_trans
      (add_nonneg (kl_nonneg (covered_pack h)) (P.Ex_nonneg fun a => hc (U a)))
      (kl_le_bill h tag c hc U)

lemma bill_with_entropy {P : Law Ω} {X : Ω → ι → α} {q : Law α} (h : covered P X q)
    (tag : α → G) (c : G → ℝ) (U : Ω → G) :
    bill tag c q P X U =
      (P.send X).kl (pack (fun _ => q)) + (P.H (ans tag X U) - P.Hcond U X) +
        P.Ex fun a => c (U a) := by
  let Z := ans tag X U
  have h1 : P.H (fun a => (U a,X a)) = P.H (fun a => (X a,Z a)) :=
    P.H_partition fun x y => by
      simp only [Z,ans,Prod.mk.injEq]
      constructor
      · rintro ⟨hu,hx⟩; rw [hu,hx]; exact ⟨rfl,rfl⟩
      · rintro ⟨hx,hz⟩; rw [hx] at hz; exact ⟨add_left_cancel hz,hx⟩
  unfold bill kl
  rw [← sum_crosspack h]
  change _ - P.Hcond X Z + _ = (_ - P.H X) + (P.H Z- P.Hcond U X)+_
  unfold Hcond; rw [h1]; ring

lemma bill_change {P : Law Ω} {X : Ω → ι → α} {q : Law α} (h : covered P X q)
    (tag : α → G) (c : G → ℝ) (U : Ω → G) (p : Law α)
    (hp : ∀ i, P.send (fun x => X x i) = p) :
    bill tag c p P X U ≤ bill tag c q P X U := by
  apply add_le_add_left
  apply sub_le_sub_right
  refine Finset.sum_le_sum fun i _ => ?_
  let x (a : Ω) := X a i
  have h1 : p.dominated q := by
    intro b hb
    have HH : 0 < P.send x b := by rw [hp i]; exact hb
    obtain ⟨a,rfl,ha⟩ := (P.send_pos_iff _ b).mp HH
    exact h a ha i
  suffices hi : (P.send x).crossE p ≤ (P.send x).crossE q by
    simpa only [crossE, Ex_send] using hi
  rw [show x = _ from rfl, hp i]
  exact sub_nonneg.mp (kl_nonneg h1)

lemma bill_condition (tag : α → G) (c : G → ℝ) (q : Law α)
    (P : Law Ω) (X : Ω → ι → α) (U : Ω → G) (W : Ω → A) :
    (P.send W).Ex (fun w => bill tag c q (P.after W w) X U) ≤
      bill tag c q P X U + P.H W := by
  let Z := ans tag X U
  have hE (f : Ω → ℝ) :
      (P.send W).Ex (fun w => (P.after W w).Ex f) = P.Ex f :=
    P.after_Ex_sum W (fun _ => f)
  have hY := Hcond_after_cond P X Z W
  have hP := P.Hcond_nonneg W (fun x => (X x,Z x))
  have hl := Hcond_le_H P W Z
  have heq := P.H_partition (X:=fun x => ((X x), Z x,W x))
    (Y:=fun x => (W x,X x,Z x)) (fun _ _ => by simp; tauto)
  have hp := P.H_pair_rev W Z
  unfold bill
  simp_rw [Ex_add,Ex_sub,Ex_finset_sum,hE]
  change _ - ((P.send W).Ex (fun w => (P.after W w).Hcond X Z)) + _ ≤
    (_-P.Hcond X Z + _)+_
  rw [← hY]
  unfold Hcond at *
  linarith


omit [DecidableEq ι] [DecidableEq τ] [DecidableEq κ] in
lemma sum_split' (e : τ ⊕ κ ≃ ι) {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ i, f i = ∑ i, f (e (.inl i)) + ∑ i, f (e (.inr i)) :=
  calc
    _ = ∑ i, f (e i) :=
      (Fintype.sum_equiv e _ f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_sum_type _

lemma bill_split (tag : α → G) (c : G → ℝ) (q : Law α)
    (P : Law Ω) (X : Ω → ι → α) (U : Ω → G) (h : covered P X q) (e : τ ⊕ κ ≃ ι) :
    let V := keep X (fun i => e (.inl i))
    let W := keep X (fun i => e (.inr i))
    (P.send W).Ex (fun w => bill tag c q (P.after W w) V U) ≤ bill tag c q P X U := by
  intro V W
  let Y := ans tag V U
  let Z := ans tag X U
  have hs (x : Ω) : Z x = Y x + tot tag (W x) := by
    unfold Z Y ans tot
    rw [sum_split' e (fun i => tag _)]
    dsimp only [V,W,keep]
    abel
  have hh (x y : Ω) : X x = X y ↔ (V x,W x) = (V y,W y) := by
    constructor
    · intro h; unfold V W keep; rw [h]
    · intro H
      funext i
      obtain ⟨t,rfl⟩ := e.surjective i
      rcases t with t|t
      · exact congrFun (congrArg Prod.fst H) t
      · exact congrFun (congrArg Prod.snd H) t
  have hpart :
      P.Hcond X Z = P.Hcond (fun x => (V x,W x)) Z := by
    unfold Hcond
    congr 1
    exact P.H_partition fun x y => by simp [hh x y]
  have hpart' :
      P.Hcond V (fun x => (W x,Z x)) = P.Hcond V (fun x => (Y x,W x)) := by
    apply Hcond_right_partition
    intro a b
    simp only [Prod.mk.injEq, hs]
    constructor
    · rintro ⟨h,he⟩; rw [h] at he; exact ⟨add_right_cancel he,h⟩
    · rintro ⟨h,h'⟩; rw [h,h']; exact ⟨rfl,rfl⟩
  have hCE : P.Hcond W Z ≤ ∑ i, P.Ex (fun x => -log (q (W x i))) := by
    have hcW : covered P W q := fun x hx _ => h x hx _
    apply le_trans (P.Hcond_le_H W Z)
    rw [← sum_crosspack hcW]
    exact sub_nonneg.mp (kl_nonneg (covered_pack hcW))
  have hE (f : Ω → ℝ) :
      (P.send W).Ex (fun w => (P.after W w).Ex f) = P.Ex f :=
    P.after_Ex_sum W (fun _ => f)
  unfold bill
  simp_rw [Ex_add,Ex_sub,Ex_finset_sum,hE, ← Hcond_after_cond]
  change _ - P.Hcond V _ + _ ≤ (_ - P.Hcond X Z) + _
  rw [sum_split' e (fun i : ι => P.Ex (fun x => -log (q (X x i)))),
    hpart,Hcond_chain,hpart']
  change _ - P.Hcond V (fun x => (Y x,W x)) + _ ≤
    ((∑ i, P.Ex fun x => -log (q (V x i))) + (∑ i, P.Ex fun x => -log (q (W x i))) - _) + _
  linarith

lemma bill_subfamily (tag : α → G) (c : G → ℝ) (q : Law α)
    (P : Law Ω) (X : Ω → ι → α) (U : Ω → G) (h : covered P X q)
    (g : τ → ι) (hg : Injective g) :
    bill tag c q P (keep X g) U ≤ bill tag c q P X U := by
  classical
  let e := (Equiv.sumCongr (Equiv.ofInjective g hg)
      (Equiv.refl {x // ¬ (fun y => y ∈ range g) x})).trans (Equiv.sumCompl (fun y => y ∈ range g))
  let V := keep X (fun i => e (.inl i))
  let W := keep X (fun i => e (.inr i))
  have H :
      bill tag c q P V U ≤ bill tag c q P X U := by
    refine le_trans ?_ (bill_split tag c q P X U h e)
    have hh := bill_through_le tag c q (P.send W) V U (P.after W)
    rw [through_after] at hh
    exact hh
  have heq : V = keep X g := rfl
  rwa [heq] at H

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
lemma covered_subfamily {P : Law Ω} {X : Ω → ι → α} {q : Law α} (h : covered P X q)
    (g : τ → ι) : covered P (keep X g) q := fun x hx _ => h x hx _

omit [Fintype ι] [DecidableEq ι] in
lemma covered_after {P : Law Ω} {X : Ω → ι → α} {q : Law α} (h : covered P X q)
    (W : Ω → A) (w : A) (hw : 0 < P.send W w) : covered (P.after W w) X q :=
  fun x hx i => h x ((after_mem hw).mp hx).2 i

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Variational
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Noisy variational construction -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {ι α G : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype G] [AddCommGroup G]

omit [AddCommGroup G] in
lemma Emp_cont : Continuous (fun P : Law (Sample ι α G) => Emp P) :=
  continuous_pi fun y => continuous_finsetSum _ fun _ _ => continuous_send_pdf _ y

omit [AddCommGroup G] in
lemma Emp_mixture (P Q : Law (Sample ι α G)) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Emp (mixture P Q t h0 h1) = t • Emp P + (1-t) • Emp Q := by
  classical
  funext x
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,Emp,send_apply,prob,mixture_Ex,Finset.sum_add_distrib,← Finset.mul_sum]


variable [Nonempty α]

lemma trial_bill_uniform (tag : α → G) (c : G → ℝ)
    (p : Law (ι → α)) (z : G) :
    bill tag c (uniform α) (p.send (fun x => (x,z-tot tag x))) Prod.fst Prod.snd =
      Fintype.card ι * log (Fintype.card α) - p.entropy +
      p.Ex fun x => c (z-tot tag x) := by
  rw [bill_send]
  unfold bill
  have HH : ans tag (fun x : ι → α => x) (fun x => z - tot tag x) =
      (fun _ => z) := funext (fun x => by
        change tot tag x + (z-tot tag x) = z
        rw [add_comm,sub_add_cancel])
  change _ - Hcond p (fun x => x) (ans tag (fun x => x) (fun x => z - tot tag x)) + _ = _
  rw [HH,Hcond_constant,H_self]
  simp only [uniform_apply, log_inv, neg_neg,Ex_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma exp_norm (a : α → ℝ) : 0 < ∑ x, exp (a x) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- The scalar potential dual test used below. -/
lemma trial_cost_with_potential (tag : α → G) (c : G → ℝ)
    (E : ℝ) (h : ∀ p : Law α, exp (-E) ≤ heatMoment ι p tag c)
    (a : α → ℝ) :
    ∃ P : Law (Sample ι α G),
      bill tag c (uniform α) P Prod.fst Prod.snd +
        ∑ i : ι, (P.Ex (fun x => a (x.1 i))-(uniform α).Ex a) ≤ E := by
  classical
  let s : ℝ := ∑ x, exp (-a x)
  have hs : 0 < s := exp_norm _
  let p : Law α := proportional (fun x => exp (-a x)) (fun _ => exp_nonneg _) hs
  have hpos (x : α) : 0 < p x := div_pos (exp_pos _) hs
  let Q := pack fun _ : ι => p
  obtain ⟨y,_,hy⟩ := Q.exists_Ex_le fun y => Q.Ex fun x => exp (-c (tot tag y - tot tag x))
  let z := tot tag y
  let W (x) := Q x * exp (-c (z - tot tag x))
  have hpW (x) : 0 < W x := mul_pos ((pack_pos _ _).mpr fun _ => hpos _) (exp_pos _)
  let D := ∑ x, W x
  have hD : exp (-E) ≤ D := le_trans (h p) hy
  have hD' : 0 < D := (exp_pos _).trans_le hD
  let R := proportional W (fun x => (hpW x).le) hD'
  let n := (Fintype.card ι : ℝ)
  have hlogp (x : α) : log (p x) = -a x - log s := by
    dsimp only [p,s]
    rw [proportional_apply,log_div (exp_pos _).ne' hs.ne', log_exp]
  have hlogQ (x) : log (Q x) = ∑ i : ι, (-a (x i) - log s) := by
    dsimp only [Q]; rw [pack_apply,Real.log_prod (fun j _ => (hpos _).ne')]
    simp_rw [hlogp]
  have hlogR (x) :
      -log (R x) = (∑ i, a (x i)) + n*log s + c (z - tot tag x) + log D := by
    change -log (W x/D) = _
    rw [log_div (hpW x).ne' hD'.ne']
    unfold W; rw [log_mul ((pack_pos _ _).mpr fun _ => hpos _).ne'
      (exp_pos _).ne',hlogQ,log_exp, Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_neg_distrib]
    unfold n; rw [Finset.card_univ,nsmul_eq_mul]; ring
  have hR : R.entropy =
      (∑ i, R.Ex (fun x => a (x i))) + n*log s + R.Ex (fun x => c (z-tot tag x)) + log D := by
    unfold entropy crossE; simp_rw [hlogR,Ex_add,Ex_finset_sum,Ex_const]
  refine ⟨R.send (fun x => (x,z-tot tag x)),?_⟩
  rw [trial_bill_uniform]
  simp_rw [Ex_send,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hce := Law.entropy_le_cross_aux (uniform α) p p.nonneg p.total.le (fun x _ => hpos _)
  rw [Law.entropy_uniform, crossE] at hce
  have Hpl (x : α) : -log (p x) = a x + log s := by rw [hlogp]; ring
  simp_rw [Hpl,Ex_add,Ex_const] at hce
  have HH : -E ≤ log D := by
    rw [← Real.exp_le_exp]; simpa only [Real.exp_log hD'] using hD
  change n*_ - _ + _ + (_ - n*_) ≤ E
  rw [hR]
  have Hn : 0 ≤ n := by dsimp [n] <;> positivity
  nlinarith

omit [AddCommGroup G] in
private lemma Emp_linear (P : Law (Sample ι α G))
    (L : (α → ℝ) →L[ℝ] ℝ) :
    L (Emp P - fun x => Fintype.card ι * uniform α x) =
      ∑ i : ι, (P.Ex (fun x => L (point (x.1 i) : α → ℝ)) -
        (uniform α).Ex (fun a => L (point a : α → ℝ))) := by
  classical
  have hh (Q : Law α) : L (fun a => Q a) = Q.Ex (fun a => L (point a : α → ℝ)) := by
    have hEq : (fun a => Q a) = ∑ i : α, Q i • (fun a => point i a) := by
      funext a
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,point_apply]
      simp
    nth_rw 1 [hEq]
    simp only [map_sum, map_smul, Ex]
    rfl
  have he : Emp P = ∑ i : ι, (fun y => P.send (fun x => x.1 i) y) := by
    funext; simp only [Finset.sum_apply, Emp]
  rw [map_sub,he,map_sum,show (fun x => Fintype.card ι * uniform α x) =
    (Fintype.card ι : ℝ) • (fun x => uniform α x) from rfl,map_smul]
  rw [hh (uniform α),Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hh, Ex_send]

/-- Version with uniform averaged one-letter marginal. -/
theorem noisy_avg (tag : α → G) (c : G → ℝ) (E : ℝ)
    (h : ∀ p : Law α, exp (-E) ≤ heatMoment ι p tag c) :
    ∃ P : Law (Sample ι α G),
      bill tag c (uniform α) P Prod.fst Prod.snd ≤ E ∧
      Emp P = fun x => Fintype.card ι * uniform α x := by
  classical
  let g (P : Law (Sample ι α G)) := Emp P - fun x => Fintype.card ι * uniform α x
  have hh : ∃ P, bill tag c (uniform α) P Prod.fst Prod.snd ≤ E ∧ g P = 0 := by
    refine Law.primal_feasible _ (bill_cont _ _ _ _ _) g (Emp_cont.sub continuous_const)
      (fun _ _ _ _ _ => bill_mixture_le _ _ _ _ _ _ _ _ _ _) ?_ ?_ E ?_
    · intro P Q t h0 h1
      unfold g; rw [Emp_mixture]
      module
    · let P : Law (ι → α) := pack (fun _ => uniform α)
      refine ⟨P.send (fun x => (x,(0:G))), ?_⟩
      unfold g
      rw [sub_eq_zero]
      ext1 x
      simp_rw [Emp,send_send]

      simp only [P,marginalPack, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    intro L
    obtain ⟨P,hP⟩ := trial_cost_with_potential tag c E h
      (fun x => L (point x : α → ℝ))
    exact ⟨P,by unfold g; rw [Emp_linear]; exact hP⟩
  obtain ⟨P,h1,h2⟩ := hh
  exact ⟨P,h1,sub_eq_zero.mp h2⟩


omit [AddCommGroup G] [Nonempty α] in
lemma same_marginal {P : Law (Sample ι α G)} (hx : exch P) (i j : ι) :
    P.send (fun a => a.1 i) = P.send (fun a => a.1 j) := by
  let e := Equiv.swap i j
  have H := congrArg (fun r : Law (Sample ι α G) => send r (fun a => a.1 i)) (hx e)
  rw [send_send] at H
  simpa [appPerm,e] using H.symm

omit [AddCommGroup G] [Nonempty α] in
lemma Emp_perm (P : Law (Sample ι α G)) (e : Equiv.Perm ι) :
    Emp (P.send (appPerm e)) = Emp P := by
  ext x
  unfold Emp
  simp_rw [send_send]
  exact Fintype.sum_equiv e _ (fun i : ι => P.send (fun a => a.1 i) x) (fun i => rfl)

/-- Symmetrize to obtain exact prescribed marginal in each coordinate. -/
theorem noisy_symm (tag : α → G) (c : G → ℝ) (E : ℝ)
    (h : ∀ p : Law α, exp (-E) ≤ heatMoment ι p tag c) :
    ∃ P : Law (Sample ι α G),
      bill tag c (uniform α) P Prod.fst Prod.snd ≤ E ∧ exch P ∧
      ∀ i : ι, P.send (fun x => x.1 i) = uniform α := by
  classical
  obtain ⟨P,hp,hp'⟩ := noisy_avg tag c E h
  let V := uniform (Equiv.Perm ι)
  let q (e : Equiv.Perm ι) := P.send (appPerm e)
  let R := V.through q
  have hx : exch R := by
    intro e
    apply ext_of_Ex; intro f
    rw [Ex_send]
    dsimp only [R,q]
    simp_rw [Ex_through,Ex_send]
    let g (d : Equiv.Perm ι) := P.Ex fun x => f (appPerm d x)
    change V.Ex (fun d => P.Ex (fun x => f (appPerm e (appPerm d x)))) = V.Ex g
    have heq (d : Equiv.Perm ι) : P.Ex (fun x => f (appPerm e (appPerm d x))) = g (d*e) := rfl
    simp_rw [heq,Ex]
    exact Fintype.sum_equiv (Equiv.mulRight e) _ _ (fun d => rfl)
  refine ⟨R,?_ ,hx,?_⟩
  · have hq (e : Equiv.Perm ι) :
        bill tag c (uniform α) (q e) Prod.fst Prod.snd ≤ E := by
      dsimp only [q]
      rw [bill_send]
      have HH := bill_subfamily tag c (uniform α) P Prod.fst Prod.snd (fun x _ i => by
        rw [uniform_apply]; positivity) e e.injective
      exact HH.trans hp
    exact le_trans (bill_through_le tag c _ _ _ _ _) ((V.Ex_mono hq).trans (V.Ex_const _).le)
  intro i; have : Nonempty ι := ⟨i⟩
  apply Law.ext; intro x
  have H (e) : Emp (q e) x = Fintype.card ι * (uniform α x) := by dsimp only [q]; rw [Emp_perm, hp']
  have H2 : Emp R x = V.Ex fun e => Emp (q e) x := by
    unfold Emp R
    simp_rw [send_apply,prob,Ex_through,Ex_finset_sum]
  have H3 : Emp R x = (Fintype.card ι : ℝ) * R.send (fun a => a.1 i) x := by
    calc
      _ = ∑ j : ι, R.send (fun a => a.1 i) x :=
        Finset.sum_congr rfl fun j _ => by rw [same_marginal hx j i]
      _ = _ := by simp
  simp_rw [H, V.Ex_const] at H2
  exact mul_left_cancel₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0) (H3.symm.trans H2)

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Blocks
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Indexed blocks of letters -/

open Function Filter Set
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real

variable {ι τ κ n m k : ℕ} {α Ω G : Type}

lemma offset_injective (j l : ℕ) (h : j+l ≤ n) : Injective (offset j l h) := by
  intro a b hab
  have H := congrArg Fin.val hab
  simp only [offset,Nat.add_left_cancel_iff] at H
  exact Fin.ext H

lemma prefix_partition (X : Ω → Letters n α) (l k : ℕ) (h : l+k ≤ n) (x y : Ω) :
    prefixB X (l+k) h x = prefixB X (l+k) h y ↔
      prefixB X l (by omega) x = prefixB X l (by omega) y ∧ readBlock X l k h x = readBlock X l k h y := by
  simp only [funext_iff]
  constructor
  · intro H; constructor
    · intro i
      exact H (i.castAdd k)
    · intro ⟨i,hi⟩
      have h1 := H (⟨l+i,by omega⟩:Fin (l+k))
      simpa only [prefixB,readBlock,keep,offset,zero_add] using h1
  · rintro ⟨H,G⟩ ⟨i,hi⟩
    by_cases hp : i < l
    · exact H ⟨i,hp⟩
    · have h1 := G (⟨i-l,by omega⟩:Fin k)
      simpa only [prefixB,readBlock,keep,offset,zero_add, Nat.add_sub_of_le (le_of_not_gt hp)]
        using h1

lemma prefix_last_partition (X : Ω → Letters n α) (l : ℕ) (h : l<n) (x y : Ω) :
    prefixB X (l+1) h x = prefixB X (l+1) h y ↔
      readLetter X l h x = readLetter X l h y ∧
      prefixB X l (by omega) x = prefixB X l (by omega) y := by
  rw [prefix_partition X l 1 h]
  have HH : readBlock X l 1 h x = readBlock X l 1 h y ↔ readLetter X l h x = readLetter X l h y :=
    ⟨fun e => congrFun e (0:Fin 1),fun e => by funext i; rw [Subsingleton.elim i 0]; exact e⟩
  rw [HH,and_comm]

lemma prefix_zero (X : Ω → Letters n α) : prefixB X 0 (by omega) = fun _ => Fin.elim0 :=
  funext fun _ => Subsingleton.elim _ _

lemma prefix_all (X : Ω → Letters n α) : prefixB X n le_rfl = X := by
  funext a ⟨i,hi⟩
  simp only [prefixB,readBlock,keep,offset,zero_add]

lemma block_cut (X : Ω → Letters n α) (j m l : ℕ) (h : j+m ≤ n) (hl : l ≤ m) :
    readBlock X j l (by omega) = prefixB (readBlock X j m h) l hl := by
  funext a ⟨i,hi⟩; simp only [prefixB,readBlock,keep,offset,zero_add]

lemma splitIx_left (l m : ℕ) (h : l+m=n) (i : Fin m) :
    splitIx l m h (.inl i) = offset l m h.le i := by
  apply Fin.ext
  simp only [splitIx,Equiv.trans_apply,finCongr_apply_coe]
  rfl

lemma splitIx_right (l m : ℕ) (h : l+m=n) (i : Fin l) :
    splitIx l m h (.inr i) = offset 0 l (by omega : 0+l≤n) i := by
  apply Fin.ext
  simp only [splitIx,Equiv.trans_apply,finCongr_apply_coe,offset,zero_add]
  rfl


section reindex
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

omit [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I] in
lemma lift_perm (g : J → I) (hg : Injective g) (e : Equiv.Perm J) :
    ∃ f : Equiv.Perm I, (∀ i, f (g i) = g (e i)) ∧ ∀ x, x ∉ range g → f x = x := by
  classical
  let T := (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl {x : I // x ∉ range g}))
    |>.trans (Equiv.sumCompl (fun x => x ∈ range g))
  let E := Equiv.sumCongr e (Equiv.refl {x : I // x ∉ range g})
  have H (x) : ((T.symm.trans E).trans T) (T x) = T (E x) := by simp
  refine ⟨(T.symm.trans E).trans T,fun i => H (.inl i),fun x hx => ?_⟩
  exact H (.inr ⟨x,hx⟩)

variable [Fintype α] [Fintype G]

lemma exch_subSample_cond {P : Law (Sample I α G)} (hx : exch P)
    (g : J → I) (hg : Injective g) (u : K → I) (hu : ∀ i, u i ∉ range g)
    (w : K → α) :
    let W := keep (fun p : Sample I α G => p.1) u
    exch ((P.after W w).send (subSample g)) := by
  intro W e
  obtain ⟨f,hf,hf'⟩ := lift_perm g hg e
  have HH := congrArg (fun R : Law (Sample I α G) => R.send fun x => (subSample g x,W x)) (hx f)
  rw [send_send] at HH
  have h1 (x : Sample I α G) : subSample g (appPerm f x) = appPerm e (subSample g x) := by
    simp only [appPerm,subSample,hf]
  have h2 (x : Sample I α G) : W (appPerm f x) = W x := by
    funext i
    simp only [W,keep,appPerm,hf' _ (hu i)]
  simp_rw [h1,h2] at HH
  rw [send_send]
  exact after_send_eq_of_send_pair_eq (X:=fun x => appPerm e (subSample g x)) (W:=W)
    (Y:=subSample g) (V:=W) HH w

end reindex

section billsplit
variable [Fintype α] [Fintype Ω] [Fintype G] [AddCommGroup G]
lemma prefix_bill (tag : α → G) (c : G → ℝ) (q : Law α)
    (P : Law Ω) (X : Ω → Letters n α) (U : Ω → G) (h : covered P X q)
    (j m : ℕ) (hh : j+m ≤ n) :
    let W := prefixB X j (by omega)
    (P.send W).Ex (fun w => bill tag c q (P.after W w) (readBlock X j m hh) U) ≤
      bill tag c q P X U := by
  intro W
  let l := n-j
  have he : j+l=n := by dsimp [l]; omega
  have hhh := bill_split tag c q P X U h (splitIx j l he)
  let V := readBlock X j l he.le
  have H1 :
      (P.send W).Ex (fun w => bill tag c q (P.after W w) V U) ≤ bill tag c q P X U := by
    simpa only [W,V,prefixB,readBlock,splitIx_left,splitIx_right] using hhh
  apply le_trans ?_ H1
  refine Ex_mono_mem _ (fun w hw => ?_)
  have hB : readBlock X j m hh = prefixB V m (by omega) := block_cut X j l m he.le (by omega)
  rw [hB]
  exact bill_subfamily tag c q _ V U
    (covered_subfamily (covered_after h _ _ hw) _) _ (offset_injective 0 m _)
end billsplit

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Rent
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Cost of a coupling of contextual rows -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A B U V W G Ω Ω' E : Type} [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] [Fintype W] [Fintype G] [Fintype E] [Nonempty E]
  [AddCommGroup G] [Fintype Ω] [Fintype Ω']
  {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

omit [DecidableEq I] in
lemma rent_first {P : Law Ω} {X : Ω → I → A} {p : Law A} (h : hasRows p P X)
    (w : A → V) :
    ∑ i, P.Hcond (readP X i) (w ∘ readP X i) = Fintype.card I * p.Hcond (fun x => x) w := by
  have heq (i : I) :
      P.Hcond (readP X i) (w ∘ readP X i) = p.Hcond (fun x => x) w := by
    rw [← h i,Hcond_send]; rfl
  simp_rw [heq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [Fintype E] [Nonempty E] in
lemma rent_nonneg (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ)
    (hc : ∀ x, 0 ≤ c x) (P : Law Ω) (X : Ω → I → A) (U : Ω → E) :
    0 ≤ rent tag w u c P X U := by
  refine add_nonneg (sub_nonneg.mpr ?_) (P.Ex_nonneg fun a => hc _)
  refine (P.Hcond_vec_le X _).trans (Finset.sum_le_sum fun i _ => ?_)
  apply Hcond_antitone
  intro a b hh
  exact congrFun (congrArg Prod.snd hh) i

omit [Fintype E] [Nonempty E] in
lemma rent_send (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ)
    (P : Law Ω) (X : Ω' → I → A) (U : Ω' → E) (b : Ω → Ω') :
    rent tag w u c (P.send b) X U = rent tag w u c P (fun a => X (b a)) (fun a => U (b a)) := by
  unfold rent; simp_rw [Hcond_send,Ex_send]
  rfl

omit [Fintype E] [Nonempty E] in
lemma rent_cont (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ)
    (X : Ω → I → A) (U : Ω → E) :
    Continuous (fun P : Law Ω => rent tag w u c P X U) :=
  ((continuous_finsetSum _ fun _ _ => continuous_Hcond _ _).sub (continuous_Hcond _ _)).add
    (continuous_Ex _)

lemma opt_spec (n : ℕ) (p : Law A) (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ) :
    let C (P : Law (WordSample n A E)) := rent tag w u c P Prod.fst Prod.snd
    (∃ P : Law (WordSample n A E), hasRows p P Prod.fst ∧ C P = opt n p tag w u c) ∧
    ∀ P : Law (WordSample n A E), hasRows p P Prod.fst → opt n p tag w u c ≤ C P := by
  classical
  intro C
  let s := {P : Law (WordSample n A E) | hasRows p P Prod.fst}
  have hs : IsCompact s := by
    apply IsClosed.isCompact
    have heq : s = ⋂ i, {P | P.send (readP Prod.fst i) = p} := by ext; simp [s,hasRows]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_eq (continuous_send _) continuous_const
  let Q := pack fun _ : Fin n => p
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have h1 : s.Nonempty := by
    refine ⟨Q.send (fun x => (x,e)),fun i => ?_⟩
    rw [send_send]; exact marginalPack _ i
  have hh := hs.image (rent_cont tag w u c Prod.fst Prod.snd)
  have H1 : (C '' s).Nonempty := h1.image _
  exact ⟨hh.sInf_mem H1,fun P h => csInf_le hh.bddBelow ⟨_, h,rfl⟩⟩

lemma opt_le_rent (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ)
    (p : Law A) (P : Law Ω) (X : Ω → Fin n → A) (U : Ω → E) (h : hasRows p P X) :
    opt n p tag w u c ≤ rent tag w u c P X U := by
  let Q := P.send (fun a => (X a,U a))
  have hh := (opt_spec n p tag w u c).2 Q (by
    intro i
    dsimp only [Q]; rw [send_send]; exact h i)
  dsimp only [Q] at hh
  rw [rent_send] at hh
  exact hh

lemma opt_nonneg (n : ℕ) (p : Law A) (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ)
    (hc : ∀ x, 0 ≤ c x) : 0 ≤ opt n p tag w u c := by
  obtain ⟨P,_,he⟩ := (opt_spec n p tag w u c).1
  rw [← he]
  exact rent_nonneg tag w u c hc P _ _


lemma Hcond_function (P : Law Ω) (X : Ω → A) (W : A → V) :
    P.Hcond X (fun x => W (X x)) = P.H X - P.H (fun x => W (X x)) := by
  unfold Hcond
  congr 1
  apply H_partition
  simp [Prod.mk.injEq]; grind

/-- Chain rule for deterministic reduction f(X). -/
lemma Hcond_reduce (P : Law Ω) (X : Ω → A) (W : Ω → V) (f : A → B) :
    P.Hcond X W = P.Hcond X (fun x => (f (X x),W x)) + P.Hcond (fun x => f (X x)) W := by
  rw [← Hcond_chain P X (fun x => f (X x)) W]
  unfold Hcond
  congr 1
  refine H_partition _ fun a b => ?_
  simp only [Prod.mk.injEq]
  constructor <;> grind

omit [Fintype E] [Nonempty E] in
/-- Improving contexts, for the same full rows and tag, reduces the rent. -/
lemma rent_antitone (tag : A → G) (w : A → V) (w' : A → W) (u : E → G) (c : E → ℝ)
    (p : V → W) (h : w' = p ∘ w)
    (P : Law Ω) (X : Ω → I → A) (U : Ω → E) :
    rent tag w u c P X U ≤ rent tag w' u c P X U := by
  subst w'
  let Y := ans tag X (fun x => u (U x))
  let W₁ := ctxt w X
  let W₂ := ctxt (p ∘ w) X
  have h (i : I) : P.Hcond (readP X i) ((p ∘ w) ∘ readP X i) =
      P.Hcond (readP X i) (w ∘ readP X i) + P.Hcond (readP W₁ i) (readP W₂ i) := by
    have h1 := Hcond_function P (readP X i) (p ∘ w)
    have h2 := Hcond_function P (readP X i) w
    have h3 := Hcond_function P (readP W₁ i) p
    change P.Hcond (readP X i) (fun x => p (w ((readP X i) x))) = _
    dsimp only [comp_apply] at h1
    rw [h1]
    change _ = P.Hcond (readP X i) (fun x => w ((readP X i) x)) +
      P.Hcond (readP W₁ i) (fun x => p (readP W₁ i x))
    rw [h2,h3]; simp only [W₁]; unfold readP ctxt; ring
  let vmap (x : I → A) (i : I) := w (x i)
  let Z₁ (x : Ω) := (Y x,W₁ x)
  let Z₂ (x : Ω) := (Y x,W₂ x)
  have hz : P.Hcond X Z₂ = P.Hcond X Z₁ + P.Hcond W₁ Z₂ := by
    nth_rw 1 [Hcond_reduce P X Z₂ vmap]
    have H : P.Hcond X (fun x => (vmap (X x), Z₂ x)) = P.Hcond X Z₁ := by
      apply Hcond_right_partition
      intro a b
      simp only [Z₁,Z₂,W₁,W₂,ctxt,vmap,Prod.mk.injEq,funext_iff,comp_apply]
      constructor
      · tauto
      · rintro ⟨hh,hx⟩
        simp [hx,hh]
    rw [H]; rfl
  have H : P.Hcond W₁ Z₂ ≤ ∑ i, P.Hcond (readP W₁ i) (readP W₂ i) := by
    refine (P.Hcond_vec_le W₁ Z₂).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Hcond_antitone P _ fun _ _ hh => congrFun (congrArg Prod.snd hh) i
  unfold rent
  refine add_le_add_left ?_ _
  change _ - P.Hcond X Z₁ ≤ _ - P.Hcond X Z₂
  rw [hz]
  simp_rw [h,Finset.sum_add_distrib]
  linarith

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Projection
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Data processing for contextual cost -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A B V W G E Ω Ω' : Type} [Fintype A] [Fintype B]
    [Fintype V] [Fintype W] [Fintype G] [Fintype E] [Nonempty E]
    [Fintype Ω] [Fintype Ω'] [AddCommGroup G] {n : ℕ}
set_option linter.unusedSectionVars false

lemma Hcond_congr {P : Law Ω} {X Y : Ω → A} {W W' : Ω → B}
    (h : ∀ a, 0 < P a → X a = Y a) (h' : ∀ a, 0 < P a → W a = W' a) :
    P.Hcond X W = P.Hcond Y W' := by
  unfold Hcond
  rw [H_congr_mem P h']
  congr 1
  refine H_congr_mem P fun a ha => ?_
  rw [h a ha,h' a ha]

lemma rent_proj_eq (tag : B → G) (w : B → V) (u : E → G) (c : E → ℝ)
    (P : Law Ω) (X : Ω → Letters n A) (U : Ω → E) (σ : A → B) :
    let Y := ctxt σ X
    rent (tag ∘ σ) (w ∘ σ) u c P X U =
      rent tag w u c P Y U +
      ((∑ i, P.Hcond (readP X i) (readP Y i)) -
        P.Hcond X (fun x => (Y x, ans tag Y (fun a => u (U a)) x))) := by
  intro Y
  let Z := ans tag Y (fun a => u (U a))
  have h1 (i : Fin n) :
      P.Hcond (readP X i) ((w ∘ σ) ∘ readP X i) =
      P.Hcond (readP X i) (readP Y i) + P.Hcond (readP Y i) (w ∘ readP Y i) := by
    let R := (w ∘ readP Y i)
    have he := Hcond_reduce P (readP X i) R σ
    change P.Hcond _ R = _ + P.Hcond (readP Y i) R
    rw [he]; congr 1
    apply Hcond_right_partition
    simp only [R,Y,ctxt,readP,comp_apply,Prod.mk.injEq]
    grind
  have h2 :
      P.Hcond X (fun x => (Z x,ctxt w Y x)) =
        P.Hcond X (fun x => (Y x,Z x)) +
        P.Hcond Y (fun x => (Z x,ctxt w Y x)) := by
    nth_rw 1 [Hcond_reduce P X _ (fun v i => σ (v i))]
    congr 1
    apply Hcond_right_partition
    intro a b
    simp only [Prod.mk.injEq,Y,ctxt,funext_iff]
    grind
  unfold rent
  change _ - P.Hcond X (fun x => (Z x,ctxt w Y x))+_ = _
  rw [h2]
  simp_rw [h1,Finset.sum_add_distrib]
  dsimp only [Z]
  ring

lemma rent_projection (tag : B → G) (w : B → V) (u : E → G) (c : E → ℝ)
    (P : Law Ω) (X : Ω → Letters n A) (U : Ω → E) (σ : A → B) :
    rent tag w u c P (ctxt σ X) U ≤ rent (tag ∘ σ) (w ∘ σ) u c P X U := by
  rw [rent_proj_eq]
  refine le_add_of_nonneg_right (sub_nonneg.mpr ?_)
  let Y := ctxt σ X
  let Z (x : Ω) := (Y x,ans tag Y (fun x => u (U x)) x)
  refine (Hcond_vec_le P X Z).trans (Finset.sum_le_sum fun i _ => ?_)
  apply Hcond_antitone
  intro a b h
  exact congrFun (congrArg Prod.fst h) i

lemma rent_congr_mem (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ)
    (P : Law Ω) {X Y : Ω → Letters n A} (U : Ω → E)
    (h : ∀ x, 0 < P x → X x=Y x) :
    rent tag w u c P X U = rent tag w u c P Y U := by
  unfold rent
  suffices H : ∑ i, P.Hcond (readP X i) (w ∘ readP X i) =
      ∑ i, P.Hcond (readP Y i) (w ∘ readP Y i) by
    have hh (x : Ω) (hx : 0 < P x) :
        (ans tag X (fun x => u (U x)) x, ctxt w X x) =
          (ans tag Y (fun x => u (U x)) x, ctxt w Y x) := by
      unfold ans ctxt; rw [h x hx]
    rw [H]
    have ht := Hcond_congr h (W:=fun x => (ans tag X (fun x => u (U x)) x, ctxt w X x))
      (W':=fun x => (ans tag Y (fun x => u (U x)) x, ctxt w Y x)) hh
    rw [ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Hcond_congr
  · exact fun x hx => congrFun (h x hx) _
  · exact fun x hx => congrArg w (congrFun (h x hx) _)

lemma opt_proj (tag : B → G) (w : B → V) (u : E → G) (c : E → ℝ)
    (p : Law A) (σ : A → B) (n : ℕ) :
    opt n (p.send σ) tag w u c = opt n p (tag ∘ σ) (w ∘ σ) u c := by
  classical
  apply le_antisymm
  · obtain ⟨P,hP,he⟩ := (opt_spec n p (tag ∘ σ) (w ∘ σ) u c).1
    rw [← he]
    let X : WordSample n A E → Letters n A := Prod.fst
    exact (opt_le_rent tag w u c (p.send σ) P (ctxt σ X) Prod.snd fun i => by
      rw [← hP i,send_send]; rfl).trans (rent_projection tag w u c P _ _ _)
  obtain ⟨P,hP,he⟩ := (opt_spec n (p.send σ) tag w u c).1
  let X : WordSample n B E → Letters n B := Prod.fst
  let Q x := pack (fun i : Fin n => p.after σ (X x i))
  let R := P.withNext Q
  let Y : WordSample n B E × (Letters n A) → Letters n A := Prod.snd
  let B0 (z : WordSample n B E × Letters n A) := X z.1
  let error (z : WordSample n B E × Letters n A) := z.1.2
  have hr : hasRows p R Y := by
    intro i
    apply ext_of_Ex; intro f
    rw [Ex_send]
    change R.Ex (fun z => f (z.2 i)) = p.Ex f
    unfold R
    rw [Ex_withNext]
    simp_rw [Q, Ex_pack_proj _ i f]
    change P.Ex (fun x => (p.after σ (readP X i x)).Ex f) = _
    rw [← Ex_send P (readP X i) (fun b => (p.after σ b).Ex f),show P.send (readP X i) = _ from hP i]
    exact p.after_Ex_sum σ (fun _ => f)
  have heq (x : WordSample n B E × Letters n A) (hx : 0 < R x) : ctxt σ Y x = B0 x := by
    rcases x with ⟨a,b⟩
    change 0 < P a * Q a b at hx
    have hpos : 0 < P a ∧ 0 < Q a b :=
      (mul_pos_iff.mp hx).resolve_right (by intro hh; linarith [hh.1,P.nonneg a])
    funext i
    have hi := (pack_pos (fun i => p.after σ (X a i)) b).mp hpos.2 i
    have hmarg := P.send_pos (readP X i) hpos.1
    rw [show P.send (readP X i) = _ from hP i] at hmarg
    exact ((after_mem hmarg).mp hi).1
  have hsrc : rent tag w u c R B0 error = opt n (p.send σ) tag w u c := by
    have h1 := send_fst_withNext P Q
    have hi := rent_send tag w u c R X Prod.snd Prod.fst
    change rent tag w u c (R.send Prod.fst) X Prod.snd = _ at hi
    rw [h1] at hi
    exact hi.symm.trans he
  refine (opt_le_rent (tag ∘ σ) (w ∘ σ) u c p R Y error hr).trans ?_
  rw [rent_proj_eq]
  let B1 := ctxt σ Y
  let Z (b : WordSample n B E × Letters n A) :=
    (B1 b, ans tag B1 (fun x => u (error x)) b)
  let Z0 (b : WordSample n B E × Letters n A) :=
    (B0 b, ans tag B0 (fun x => u (error x)) b)
  change rent tag w u c R B1 error + (_ - R.Hcond Y Z) ≤ _
  rw [rent_congr_mem tag w u c R error heq,hsrc]
  suffices H : ∑ i, R.Hcond (readP Y i) (readP B1 i) ≤ R.Hcond Y Z by linarith
  have hZ : R.Hcond Y Z = R.Hcond Y Z0 :=
    Hcond_congr (fun _ _ => rfl) fun x hx => by unfold Z Z0 ans; rw [show B1 x = B0 x from heq x hx]
  rw [hZ]
  apply le_trans (b:=R.Hcond Y Prod.fst)
  · have H1 : R.Hcond Y Prod.fst = P.Ex (fun x => (Q x).entropy) := by
      have H := Hcond_withNext' P Q (fun _ y => y)
      simpa only [H_self] using H
    have H2 (i : Fin n) : R.Hcond (readP Y i) (readP B1 i) = p.Hcond (fun a => a) σ := by
      rw [← hr i]
      rw [Hcond_send]; rfl
    have H3 (i : Fin n) :
        P.Ex (fun x => (p.after σ (X x i)).entropy) = p.Hcond (fun a => a) σ := by
      rw [Hcond_after]
      simp_rw [H_self]
      have hi := hP i
      rw [← hi,Ex_send]; rfl
    rw [H1]; simp_rw [Q,entropy_pack,H2,Ex_finset_sum,H3]; exact le_rfl
  · apply Hcond_antitone
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    cases (show a=a' from h)
    rfl

lemma opt_refined (tag : B → G) (w : B → V) (w' : A → W) (u : E → G) (c : E → ℝ)
    (p : Law A) (σ : A → B) (n : ℕ) (g : W → V) (h : w ∘ σ = g ∘ w') :
    opt n p (tag ∘ σ) w' u c ≤ opt n (p.send σ) tag w u c := by
  rw [opt_proj tag w]
  obtain ⟨P,hP,he⟩ := (opt_spec n p (tag ∘ σ) (w ∘ σ) u c).1
  exact (opt_le_rent _ _ _ _ p P _ _ hP).trans
    ((rent_antitone _ w' (w ∘ σ) u c g h P Prod.fst Prod.snd).trans he.le)

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Prefix
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Entropy increments along a prefix -/

open Function Set Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {n m : ℕ} {α Ω G : Type} [Fintype α] [Fintype Ω] [Fintype G]

lemma rate_lt (P : Law Ω) (X : Ω → Letters n α) {j : ℕ} (h : j < n) :
    rateH P X j = P.Hcond (readLetter X j h) (prefixB X j h.le) :=
  dite_eq_left h

lemma H_prefix (P : Law Ω) (X : Ω → Letters n α) (l : ℕ) (h : l ≤ n) :
    P.H (prefixB X l h) = ∑ j ∈ Finset.range l, rateH P X j := by
  induction l with
  | zero =>
    rw [prefix_zero, H_constant]; simp
  | succ l ih =>
    have hh := P.H_partition (X:=prefixB X (l+1) h)
      (Y:=fun x => (readLetter X l h x, prefixB X l (by omega) x))
      (by intro x y; simp only [Prod.mk.injEq]; exact prefix_last_partition X l h x y)
    rw [hh,H_pair_chain, ih, Finset.sum_range_succ, rate_lt _ _ h]

lemma H_post_prefix (P : Law Ω) (X : Ω → Letters n α) (j l : ℕ) (h : j+l ≤ n) :
    let W := prefixB X j (by omega)
    (P.send W).Ex (fun w => (P.after W w).H (readBlock X j l h)) =
      ∑ i ∈ Finset.range l, rateH P X (j+i) := by
  intro W
  rw [← Hcond_after,Hcond]
  have H : P.H (prefixB X (j+l) h) = P.H (fun x => (readBlock X j l h x, W x)) := by
    refine P.H_partition fun x y => ?_
    rw [prefix_partition, Prod.mk.injEq]
    exact and_comm
  rw [← H,H_prefix]
  dsimp only [W]
  rw [H_prefix, Finset.sum_range_add]
  ring


lemma conditional_block_exch {P : Law (S n α G)} (hp : exch P)
    {j m} (hh : j+m ≤ n) (w : Letters j α) :
    exch ((P.after (prefixB Prod.fst j (by omega)) w).send (fun p =>
      (readBlock Prod.fst j m hh p,p.2))) := by
  apply exch_subSample_cond hp (offset j m hh) (offset_injective _ _ _)
    (offset 0 j (by omega))
  rintro i ⟨b,hb⟩
  have H := congrArg Fin.val hb
  simp only [offset] at H
  omega

lemma conditional_block_marg {P : Law (S n α G)} (hp : exch P)
    {j m} (hh : j+m ≤ n) (w : Letters j α) (i : Fin m) :
    let R := P.after (prefixB Prod.fst j (by omega)) w
    R.send (fun x => readBlock Prod.fst j m hh x i) =
      R.send (readLetter Prod.fst j (by have := i.isLt; omega)) := by
  intro R
  let i₀ : Fin m := ⟨0,by have := i.isLt; omega⟩
  have he := same_marginal (conditional_block_exch hp hh w) i i₀
  simp only [send_send] at he
  exact he

lemma rate_antitone_succ {P : Law (S n α G)} (hp : exch P)
    {j} (h : j+1 < n) : rateH P Prod.fst (j+1) ≤ rateH P Prod.fst j := by
  let X : S n α G → Letters n α := Prod.fst
  let W := prefixB X j (by omega)
  let V := prefixB X (j+1) h.le
  have H : P.Hcond (readLetter X (j+1) h) W = P.Hcond (readLetter X j (by omega)) W := by
    rw [Hcond_after,Hcond_after]
    have HH (w) := conditional_block_marg hp (j:=j) (m:=2) (by omega) w (1:Fin 2)
    have hEq (w : Letters j α) :
        (P.after W w).send (readLetter X (j+1) h) =
          (P.after W w).send (readLetter X j (by omega)) := HH w
    simp_rw [Law.H,hEq]
  rw [rate_lt _ _ h, rate_lt _ _ (by omega : j < n)]
  change P.Hcond _ V ≤ P.Hcond (readLetter X j _) W
  rw [← H]
  apply Hcond_antitone
  exact fun a b hh => ((prefix_last_partition X j (by omega) a b).mp hh).2

lemma rate_antitone {P : Law (S n α G)} (hp : exch P) :
    Antitone (rateH P Prod.fst) := by
  refine antitone_nat_of_succ_le fun k => ?_
  by_cases h : k+1<n
  · exact rate_antitone_succ hp h
  rw [rateH,dite_eq_right h]
  unfold rateH
  split
  · exact Hcond_nonneg _ _ _
  · exact le_rfl

lemma rate_bdd (P : Law Ω) (X : Ω → Letters n α) (j : ℕ) :
    rateH P X j ≤ log (Fintype.card α) := by
  rw [rateH]
  split
  · exact (Hcond_le_H P _ _).trans (H_card _ _)
  · cases Fintype.card α with
    | zero => simp
    | succ k => apply log_nonneg; simp

/-- The joint divergence of the conditional block from the product of its row marginals. -/
lemma avg_block_kl {P : Law (S n α G)} (hp : exch P)
    {j m} (hh : j+m ≤ n) (hj : j<n) :
    let X : S n α G → Letters n α := Prod.fst
    let W := prefixB X j hj.le
    let V := readBlock X j m hh
    (P.send W).Ex (fun w =>
      let R := P.after W w
      kl (R.send V) (pack (fun _ : Fin m => R.send (readLetter X j hj)))) =
      ∑ i ∈ Finset.range m, (rateH P X j - rateH P X (j+i)) := by
  intro X W V
  let f := readLetter X j hj
  let A (w : Letters j α) := P.after W w
  have hk (w : Letters j α) :
      kl ((A w).send V) (pack (fun _ : Fin m => (A w).send f)) =
        (m:ℝ) * (A w).H f - (A w).H V := by
    have hm (i : Fin m) := conditional_block_marg hp hh w i
    have hm' (i : Fin m) :
        ((A w).send V).send (fun x => x i) = (A w).send f := by rw [send_send]; exact hm i
    have he : dominated ((A w).send V) (pack (fun _ : Fin m => (A w).send f)) := by
      intro x hx
      rw [pack_pos]
      intro i
      rw [← hm' i]; exact send_pos _ _ hx
    rw [kl,crossE_pack he]
    simp_rw [hm']
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  change (P.send W).Ex (fun w => kl ((A w).send V) (pack (fun _ : Fin m => (A w).send f))) = _
  have h1 : (P.send W).Ex (fun w => (A w).H f) = rateH P X j :=
    (rate_lt P X hj ▸ Hcond_after P f W).symm
  have h2 : (P.send W).Ex (fun w => (A w).H V) = _ := H_post_prefix P X j m hh
  simp_rw [hk,Ex_sub,Ex_lmul,h1,h2,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul]

lemma kl_uniform {α : Type} [Fintype α] [Nonempty α]
    (P : Law (Letters n α)) :
    P.kl (pack (fun _ : Fin n => uniform α)) =
      n*log (Fintype.card α) - P.entropy := by
  have h : P.dominated (pack (fun _ => uniform α)) := by
    intro x _
    rw [pack_pos]
    intro i
    rw [uniform_apply]
    positivity
  unfold kl
  rw [crossE_pack h]
  simp_rw [crossE, uniform_apply, log_inv,neg_neg,Ex_const,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

lemma sum_deficit (P : Law Ω) [Nonempty α] (X : Ω → Letters n α) :
    ∑ j ∈ Finset.range n, (log (Fintype.card α)-rateH P X j) =
      (P.send X).kl (pack (fun _ => uniform α)) := by
  have h := H_prefix P X n le_rfl
  rw [prefix_all] at h
  rw [Finset.sum_sub_distrib,kl_uniform,← h]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; rfl

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Select
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Selecting conditional iid comparator -/
open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Real Law

private lemma choose_slow {a : ℕ → ℝ} (ha : Monotone a)
    (h0 : ∀ j, 0 ≤ a j) {E : ℝ} (hE : 0 ≤ E) (T N m : ℕ)
    (hN : 0 < N) (hm : m ≤ N) (hT : 3*N ≤ T)
    (hh : ∑ j ∈ Finset.range T, a j ≤ E) :
    ∃ j, j < N ∧ a j ≤ E/N ∧
      ∑ i ∈ Finset.range m, (a (j+i)-a j) ≤ m^2*E/(N:ℝ)^2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  let D := E/N
  have hs (l : ℕ) (hl : l ≤ 2*N) : a l ≤ D := by
    have Hlt : ∑ j ∈ Finset.range (l+N), a j ≤ E :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun i _ _ => h0 i)) hh
    rw [Finset.sum_range_add] at Hlt
    have H : ∑ _ ∈ Finset.range N, a l ≤ ∑ i ∈ Finset.range N, a (l+i) :=
      Finset.sum_le_sum fun i _ => ha (by omega : l ≤ l+i)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
    apply (le_div_iff₀ hp).mpr
    have : 0 ≤ ∑ j ∈ Finset.range l, a j := Finset.sum_nonneg fun j _ => h0 j
    linarith
  have HD : 0 ≤ D := div_nonneg hE hp.le
  have hr (i : ℕ) (hi : i ≤ m) :
      ∑ j ∈ Finset.range N, (a (j+i)-a j) ≤ m*D := by
    have h1 := Finset.sum_range_add a N i
    have h2 := Finset.sum_range_add a i N
    have hcmp : ∑ j ∈ Finset.range i, a (N+j) ≤ ∑ j ∈ Finset.range i, D := by
      apply Finset.sum_le_sum
      intro j hj
      apply hs; rw [Finset.mem_range] at hj; omega
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hcmp
    have hl : 0 ≤ ∑ j ∈ Finset.range i, a j := Finset.sum_nonneg fun j _ => h0 j
    have hle : (i:ℝ)*D ≤ (m:ℝ)*D := by gcongr
    rw [show i+N=N+i by omega] at h2
    simp_rw [show ∀ j, j+i=i+j from fun j => add_comm _ _, Finset.sum_sub_distrib]
    linarith
  let f j := ∑ i ∈ Finset.range m, (a (j+i)-a j)
  have hAvg : ∑ j ∈ Finset.range N, f j ≤ ∑ i ∈ Finset.range N, ((m:ℝ)^2*E/(N:ℝ)^2) := by
    unfold f
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i ∈ Finset.range m, ((m:ℝ)*D) :=
        Finset.sum_le_sum fun i hi => hr i (Finset.mem_range.mp hi).le
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,D]; field_simp
  by_contra! hy
  apply (not_lt_of_ge hAvg)
  refine Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hN⟩ (fun j hj => ?_)
  have hj := Finset.mem_range.mp hj

  exact hy _ hj (hs _ (by omega))

variable {α G Ω : Type} [Fintype α] [Fintype G] [Fintype Ω] [AddCommGroup G]

omit [AddCommGroup G] in
private lemma choose3 (P : Law Ω) (a b c : Ω → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : P.Ex a ≤ A) (h2 : P.Ex b ≤ B) (h3 : P.Ex c ≤ C) :
    ∃ x, 0 < P x ∧ a x ≤ 3*A ∧ b x ≤ 3*B ∧ c x ≤ 3*C := by
  obtain ⟨x,hx,hh⟩ := P.exists_le_Ex fun x => a x*A⁻¹+b x*B⁻¹+c x*C⁻¹
  have H : a x/A+b x/B+c x/C ≤ 3 := by
    simp_rw [Ex_add,Ex_mul, ← div_eq_mul_inv] at hh
    linarith [(div_le_one hA).mpr h1,(div_le_one hB).mpr h2,(div_le_one hC).mpr h3]
  have hI := div_nonneg (ha x) hA.le
  have hJ := div_nonneg (hb x) hB.le
  have hK := div_nonneg (hc x) hC.le
  exact ⟨x,hx,(div_le_iff₀ hA).mp (by linarith),(div_le_iff₀ hB).mp
    (by linarith),(div_le_iff₀ hC).mp (by linarith)⟩

lemma kl_covered {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Law Ω) (X : Ω → ι → α) (q : Law α) (h : ∀ i, P.send (fun a => X a i) = q) :
    covered P X q := by
  intro a ha i
  rw [← h i]
  exact P.send_pos (fun a => X a i) ha


theorem select_context (tag : α → G) (c : G → ℝ) (hc : ∀ x, 0 ≤ c x)
    (T N m : ℕ) (hm0 : 0 < m) (hm : m ≤ N) (hT : 3*N ≤ T)
    (E : ℝ) (hE : 0 < E) [Nonempty α]
    (h : ∀ p : Law α, exp (-E) ≤ heatMoment (Fin T) p tag c) :
    ∃ (p : Law α) (Ψ : Law (WordSample N α G)), exch Ψ ∧
      (∀ i : Fin N, Ψ.send (fun a => a.1 i) = p) ∧
      log (Fintype.card α) - p.entropy ≤ 3*(E/N) ∧
      bill tag c p Ψ Prod.fst Prod.snd ≤ 3*E ∧
      tv (Ψ.send (prefixB Prod.fst m hm)) (iid p m) ≤ 2*m*√E/N := by
  obtain ⟨P,hp,hx,hu⟩ := noisy_symm tag c E h
  let X : WordSample T α G → Letters T α := Prod.fst
  let L := log (Fintype.card α)
  let a j := L-rateH P X j
  have h0 : 0 < N := by omega
  have h1 (j : ℕ) : 0 ≤ a j := sub_nonneg.mpr (rate_bdd P X j)
  let u := uniform α
  have hcov : covered P X u := kl_covered P X u hu
  have heq : ∑ j ∈ Finset.range T, a j ≤ E := by
    have H := kl_le_bill hcov tag c hc Prod.snd
    dsimp only [a,L]
    rw [sum_deficit]
    exact le_trans (le_trans
      (le_add_of_nonneg_right (P.Ex_nonneg fun x => hc (x.2))) H) hp
  obtain ⟨j,hj,hb,hj'⟩ := choose_slow (a:=a) (fun x y hh =>
    sub_le_sub_left (rate_antitone hx hh) _) h1 hE.le T N m h0 hm hT heq
  let W := prefixB X j (by omega)
  let V := readBlock X j N (by omega)
  let Y := readBlock X j m (by omega)
  let R (w) := P.after W w
  let H := readLetter X j (by omega)
  let ν (w) := (R w).send H
  let Pw := P.send W
  let b (w) := L-(ν w).entropy
  let k (w) := bill tag c u (R w) V Prod.snd
  let d (w) := kl ((R w).send Y) (pack (fun _ : Fin m => ν w))
  have Hb (w : Letters j α) : 0 ≤ b w :=
    sub_nonneg.mpr (entropy_le_log_card _)
  have Hk (w : Letters j α) : 0 ≤ k w := by
    apply bill_nonneg _ tag c hc
    intro a _ _
    rw [uniform_apply]
    positivity
  have hv (w) (i : Fin m) :
      (R w).send (fun x => Y x i) = ν w := conditional_block_marg hx (j:=j) (m:=m) (by omega) w i
  have hv' (w) (i : Fin N) :
      (R w).send (fun x => V x i) = ν w := conditional_block_marg hx (j:=j) (m:=N) (by omega) w i
  have Hd (w : Letters j α) : 0 ≤ d w := kl_nonneg
    (covered_pack (kl_covered _ _ _ (hv w)))
  have Hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have HN : (0:ℝ) < N := by exact_mod_cast h0
  have H1 : Pw.Ex b ≤ E/N := by
    unfold b ν Pw
    rw [Ex_sub,Ex_const]
    exact le_trans (le_of_eq (by
      dsimp only [a]
      rw [rate_lt P X (show j<T by omega),Hcond_after]; rfl)) hb
  have H2 : Pw.Ex k ≤ E := le_trans
    (prefix_bill tag c u P X _ hcov j N (by omega)) hp
  have H3 : Pw.Ex d ≤ (m:ℝ)^2*E/N^2 := by
    unfold Pw d
    have HH := avg_block_kl hx (j:=j) (m:=m) (by omega) (by omega)
    apply le_trans (b:=∑ i ∈ Finset.range m, (rateH P X j - rateH P X (j+i))) HH.le
    apply le_trans (b:=∑ i ∈ Finset.range m, (a (j+i)-a j)) ?_ hj'
    apply Finset.sum_le_sum; intro i _; dsimp only [a] <;> linarith
  obtain ⟨w,hw,h1,h2,h3⟩ := choose3 Pw b k d Hb Hk Hd (E/N) E ((m:ℝ)^2*E/N^2)
    (by positivity) hE (by positivity) H1 H2 H3
  let Ψ := (R w).send (fun x => (V x,x.2))
  have hmx := conditional_block_exch hx (j:=j) (m:=N) (by omega) w
  refine ⟨ν w,Ψ,hmx,fun i => ?_,h1,?_,?_⟩
  · dsimp only [Ψ]
    rw [send_send]; exact hv' w i
  · dsimp only [Ψ]
    rw [bill_send]
    exact (bill_change (covered_subfamily (covered_after hcov W w hw) (offset j N (by omega)))
      tag c Prod.snd (ν w) (hv' w)).trans h2
  · have hh : Ψ.send (prefixB Prod.fst m hm) = (R w).send Y := by
      unfold Ψ; rw [send_send, show Y = _ from block_cut X j N m (by omega) hm]; rfl
    rw [hh]
    let v := tv ((R w).send Y) (iid (ν w) m)
    have ht : v^2 ≤ 3*((m:ℝ)^2*E/N^2) :=
      (tv_sq_le_kl (covered_pack (kl_covered _ _ _ (hv w)))).trans h3
    have h4 : 3*((m:ℝ)^2*E/N^2) ≤ (2*m*√E/N)^2 := by
      rw [div_pow,mul_pow,mul_pow, sq_sqrt hE.le]
      have H := pow_pos HN 2
      field_simp <;> nlinarith
    change v ≤ _
    nlinarith [ht.trans h4,sqrt_nonneg E,show 0 ≤ 2*m*√E/N by positivity]

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Context
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A V W G E α β Ω Ω' : Type} [Fintype A] [Fintype G] [AddCommGroup G]
    [Fintype α] [Fintype β] [Fintype Ω] [Fintype Ω'] [Fintype V] [Fintype W]
    [Fintype E] [Nonempty E] {n : ℕ}
set_option linter.unusedSectionVars false

lemma refines_refl (p : Labelled A) : refines p p := by
  refine ⟨id,?_⟩; exact send_id p.law

lemma refines_trans {p q r : Labelled A} :
    refines p q → refines q r → refines p r := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩
  rw [← hu,send_send] at hv
  exact ⟨v ∘ u,hv⟩

lemma I_anti (tag : A → G) {P Q : Labelled A} (h : refines P Q) (r : ℕ) :
    fundI tag P r ≤ fundI tag Q r := by
  obtain ⟨u,hu⟩ := h
  unfold fundI
  rw [← hu]
  let f (x : A×P.obs) := (x.1,u x.2)
  exact opt_refined (tag ∘ Prod.fst) Prod.snd Prod.snd (fun _ : Unit => 0) (fun _ => 0) P.law f r u rfl

lemma K_anti (tag : A → G) (c : G → ℝ) {P Q : Labelled A}
    (h : refines P Q) (m r : ℕ) : fundK tag c P m r ≤ fundK tag c Q m r := by
  obtain ⟨u,hu⟩ := h
  let X (x : A × P.obs) := (x.1,u x.2)
  let f (x : Letters m _) i := X (x i)
  have H : lblP Q m = (lblP P m).send f := by
    unfold lblP iid; rw [show Q.law = _ from hu.symm]
    exact (sendPack (fun _ : Fin m => P.law) (fun _ => X)).symm
  unfold fundK
  rw [H]
  exact opt_refined (lblSum tag Q m) (lblCtx Q m) (lblCtx P m) id c (lblP P m) f r (fun x i => u (x i)) rfl

lemma G_anti (tag : A → G) {P Q : Labelled A} (h : refines P Q)
    (m : ℕ) : fundG tag P m ≤ fundG tag Q m := by
  obtain ⟨u,hu⟩ := h
  let X (x : A × P.obs) := (x.1,u x.2)
  let f (x : Letters m _) i := X (x i)
  have H : lblP Q m = (lblP P m).send f := by
    unfold lblP iid; rw [show Q.law = _ from hu.symm]
    exact (sendPack (fun _ : Fin m => P.law) (fun _ => X)).symm
  unfold fundG
  rw [H,Hcond_send]
  apply Hcond_antitone
  intro a b hh
  funext i
  exact congrArg u (congrFun hh i)

lemma fundG_one (tag : A → G) (hi : Injective tag) (P : Labelled A) :
    fundG tag P 1 = P.law.Hcond Prod.fst Prod.snd := by
  let Q := lblP P 1
  have h : Q.send (fun x => x 0) = P.law := marginalPack _ _
  rw [← h,Hcond_send]
  unfold fundG Hcond
  congr 1
  · refine H_partition _ fun a b => ?_
    unfold lblSum lblCtx tot
    simp only [Fin.sum_univ_one,comp_apply,Prod.mk.injEq,hi.eq_iff,funext_iff]
    simp [Fin.forall_fin_one]
  · refine H_partition _ fun a b => ?_
    simp [funext_iff,lblCtx, Fin.forall_fin_one]

lemma iid_succ (P : Law A) (m : ℕ) :
    iid P (m+1) = (P.tensorP (iid P m)).send appendOne := by
  apply ext_by_products
  intro f
  dsimp only [iid]
  rw [Ex_send,Ex_tensorP]
  rw [pack_Ex_prod _ f]
  simp_rw [Fin.prod_univ_succ]
  unfold appendOne
  simp only [Fin.cons_zero,Fin.cons_succ]
  simp_rw [Ex_lmul,pack_Ex_prod _ (fun i : Fin m => f i.succ),Ex_mul]

lemma cons_part {m : ℕ} {a b : A} {x y : Letters m A} :
    (Fin.cons a x : Letters (m+1) A) = Fin.cons b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0,by funext i; simpa using congrFun h i.succ⟩
  · rintro ⟨rfl,rfl⟩; rfl


lemma Hcond_tensor (P : Law Ω) (Q : Law Ω') (X : Ω → α) (Z : Ω' → β)
    (Y : Ω → V) (T : Ω' → W) :
    (P.tensorP Q).Hcond (fun x => (X x.1,Z x.2)) (fun x => (Y x.1,T x.2)) =
      P.Hcond X Y + Q.Hcond Z T := by
  unfold Hcond
  rw [H_partition (X:=fun (x:Ω×Ω') => ((X x.1,Z x.2),(Y x.1,T x.2)))
    (Y:=fun x => ((X x.1,Y x.1),(Z x.2,T x.2))) _ (fun _ _ => by simp; tauto)]
  rw [H_tensorP P Q (fun x => (X x,Y x)) (fun x => (Z x,T x)),H_tensorP]; ring

lemma Hcond_tensor_right (P : Law Ω) (Q : Law Ω') (Z : Ω' → β)
    (Y : Ω → V) (T : Ω' → W) :
    (P.tensorP Q).Hcond (fun x => Z x.2) (fun x => (Y x.1,T x.2)) = Q.Hcond Z T := by
  let X (_x : Ω) := ()
  rw [show Q.Hcond Z T = P.Hcond X Y + Q.Hcond Z T by
        rw [Hcond_determined (P:=P) (X:=X) (W:=Y) (fun _ _ _ => rfl)]; ring,
    ← Hcond_tensor]
  unfold Hcond
  congr 1
  apply H_partition
  simp only [Prod.mk.injEq, X]; tauto

lemma lbl_succ_sum (tag : A → G) (P : Labelled A) (m : ℕ)
    (x : (A×P.obs) × Letters m (A × P.obs)) :
    lblSum tag P (m+1) (appendOne x) = tag x.1.1 + lblSum tag P m x.2 := by
  unfold lblSum tot; rw [Fin.sum_univ_succ]; rfl

lemma lbl_succ_ctx (P : Labelled A) (m : ℕ)
    (x : (A×P.obs) × Letters m (A × P.obs)) :
    lblCtx P (m+1) (appendOne x) = appendOne (x.1.2,lblCtx P m x.2) := by
  funext i
  cases i using Fin.cases <;> simp [lblCtx,appendOne]

lemma fundG_succ (tag : A → G) (P : Labelled A) (m : ℕ) :
    let Q := P.law.tensorP (lblP P m)
    let X (x : (A×P.obs) × Letters m (A×P.obs)) := tag x.1.1 + lblSum tag P m x.2
    let Z (x : (A×P.obs) × Letters m (A×P.obs)) := (x.1.2,lblCtx P m x.2)
    fundG tag P (m+1) = Q.Hcond X Z := by
  intro Q X Z
  unfold fundG
  rw [show lblP P (m+1)=Q.send appendOne from iid_succ P.law m,Hcond_send]
  simp_rw [lbl_succ_sum,lbl_succ_ctx]
  refine Hcond_right_partition _ X (fun x y => ?_)
  unfold appendOne Z
  simp only [cons_part,Prod.mk.injEq]

lemma fundG_mono (tag : A → G) (P : Labelled A) : Monotone (fundG tag P) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [fundG_succ]
  let Q := lblP P i
  let R := P.law.tensorP Q
  let W (x : (A×P.obs) × Letters i (A×P.obs)) := (x.1, lblCtx P i x.2)
  let X (x : (A×P.obs) × Letters i (A×P.obs)) := tag x.1.1 + lblSum tag P i x.2
  have hr : R.Hcond X W = R.Hcond (fun x => lblSum tag P i x.2) W := by
    unfold Hcond
    congr 1
    apply H_partition
    intro x y
    simp only [W,X,Prod.mk.injEq]
    constructor
    · rintro ⟨h,h1,h2⟩; rw [h1] at h; exact ⟨add_left_cancel h,h1,h2⟩
    · rintro ⟨h,h1,h2⟩; exact ⟨by rw [h,h1],h1,h2⟩
  have he : R.Hcond (fun x => lblSum tag P i x.2) W = fundG tag P i :=
    Hcond_tensor_right P.law Q (lblSum tag P i) (fun x => x) (lblCtx P i)
  change fundG tag P i ≤ R.Hcond X _
  rw [← hr.trans he]
  apply Hcond_antitone
  intro x y h
  have H1 := congrArg Prod.fst h
  have H2 := congrArg Prod.snd h
  exact Prod.ext (show x.1.2=y.1.2 from congrArg Prod.snd H1) (show lblCtx P i x.2=lblCtx P i y.2 from H2)

lemma opt_succ (p : Law A) (tag : A → G) (w : A → V)
    (u : E → G) (c : E → ℝ) (n : ℕ) :
    opt n p tag w u c ≤ opt (n+1) p tag w u c := by
  obtain ⟨P,hP,he⟩ := (opt_spec (n+1) p tag w u c).1
  let X : WordSample (n+1) A E → Letters (n+1) A := Prod.fst
  let U : WordSample (n+1) A E → E := Prod.snd
  let Y (x : _) (i : Fin n) := X x i.succ
  let A' := readP X 0
  let W (x) := ans tag X (fun x => u (U x)) x
  let Z (x) := ans tag Y (fun x => u (U x)) x
  let WX (x : WordSample (n+1) A E) := (W x,ctxt w X x)
  let WY (x : WordSample (n+1) A E) := (Z x,ctxt w Y x)
  have hr : rent tag w u c P Y U ≤ rent tag w u c P X U := by
    have h :
        P.Hcond X WX = P.Hcond Y (fun x => (A' x,WX x))+P.Hcond A' WX := by
      rw [← Hcond_chain]
      unfold Hcond
      congr 1
      refine H_partition _ fun x y => ?_
      have hX : X x = X y ↔ Y x = Y y ∧ A' x = A' y := by
        constructor
        · intro h; dsimp only [Y,A',readP]; rw [h]; exact ⟨rfl,rfl⟩
        · rintro ⟨h1,h2⟩; funext i
          cases i using Fin.cases with
          | zero => exact h2
          | succ j => exact congrFun h1 j
      simp only [Prod.mk.injEq,hX]
    have hc : P.Hcond Y (fun x => (A' x,WX x)) ≤ P.Hcond Y WY := by
      refine Hcond_antitone _ _ fun x y hh => ?_
      change (Z x,ctxt w Y x) = _
      have heW (x) : W x = tag (A' x)+Z x := by
        unfold W Z ans tot
        rw [Fin.sum_univ_succ,add_assoc]
        rfl
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      have h3 : W x=W y := congrArg (fun a : G×_ => a.1) h2
      have h4 : ctxt w X x=ctxt w X y := congrArg (fun a : G×_ => a.2) h2
      rw [heW,heW, show A' x = A' y from h1] at h3
      exact Prod.ext (add_left_cancel h3) (funext fun i => congrFun h4 i.succ)
    have hd : P.Hcond A' WX ≤ P.Hcond A' (w ∘ A') := by
      refine Hcond_antitone P _ (fun x y hh => ?_)
      have he : ctxt w X x = ctxt w X y := congrArg (fun a : G×_ => a.2) hh
      exact congrFun he 0
    unfold rent
    refine add_le_add_left ?_ _
    change _ - P.Hcond Y WY ≤ _ - P.Hcond X WX
    rw [Fin.sum_univ_succ,h]
    have hEq (i : Fin n) : readP X i.succ = readP Y i := rfl
    simp_rw [hEq]
    change _ ≤ P.Hcond A' (w ∘ A')+_ - _
    linarith
  exact (opt_le_rent tag w u c p P Y U fun i => hP i.succ).trans (hr.trans he.le)

lemma fundI_mono (tag : A → G) (P : Labelled A) : Monotone (fundI tag P) :=
  monotone_nat_of_le_succ (fun n => opt_succ P.law (tag ∘ Prod.fst) Prod.snd
    (fun _ : Unit => 0) (fun _ => 0) n)

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Observe
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The block observation -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A V G E Ω Ω' : Type} [Fintype A] [Fintype G] [AddCommGroup G]
    [Fintype Ω] [Fintype Ω']
set_option linter.unusedSectionVars false


lemma full_pair (p : Law (Ω×Ω')) :
    p.Hcond (fun x => x) Prod.snd = p.Hcond Prod.fst Prod.snd := by
  unfold Hcond
  congr 1
  exact H_partition _ (by simp)

lemma G_as_sum (tag : A → G) (P : Labelled A) (m) :
    fundG tag P m = (sumLaw tag P m).Hcond (fun x => x) Prod.snd := by
  rw [full_pair]
  unfold sumLaw fundG; rw [Hcond_send]

lemma I_single (tag : A → G) (hi : Injective tag) (P : Labelled A) :
    fundG tag P 1 = P.law.Hcond (fun x => x) Prod.snd :=
  (fundG_one _ hi P).trans (full_pair P.law).symm

lemma K_as_sum (tag : A → G) (c : G → ℝ) (P : Labelled A) (m n) :
    fundK tag c P m n = opt n (sumLaw tag P m) Prod.fst Prod.snd (fun x => x) c :=
  (opt_proj Prod.fst Prod.snd (fun x => x) c (lblP P m) (fun a => (lblSum tag P m a,lblCtx P m a)) n).symm

lemma sumLaw_succ (tag : A → G) (P : Labelled A) (m) :
    sumLaw tag P (m+1) = (P.law.tensorP (sumLaw tag P m)).send (sumPlus tag P m) := by
  unfold sumLaw
  rw [show lblP P (m+1) = _ from iid_succ P.law m,send_send]
  have hQ := send_tensorP P.law (lblP P m) (fun x => x)
    (fun a => (lblSum tag P m a,lblCtx P m a))
  rw [send_id] at hQ
  rw [← hQ,send_send]
  simp_rw [lbl_succ_sum,lbl_succ_ctx]
  rfl

lemma observe_refines (tag : A → G) (P : Labelled A) (m : ℕ) :
    refines (observe tag P m) P := by
  refine ⟨fun x => x.2 0,?_⟩
  dsimp only [observe]
  rw [send_send]
  have he : (fun x : (A × P.obs) × (G × Letters m P.obs) =>
      ((rowPlus tag P m x).1,(rowPlus tag P m x).2.2 0)) = Prod.fst := by
    funext x; rfl
  rw [he, send_fst_tensorP]

lemma rowPlus_inj (tag : A → G) (P : Labelled A) (m : ℕ) :
    Injective (rowPlus tag P m) := by
  rintro ⟨⟨a,b⟩,⟨s,w⟩⟩ ⟨⟨a',b'⟩,⟨s',w'⟩⟩ he
  simp only [rowPlus,sumPlus,Prod.mk.injEq,appendOne,cons_part] at *
  grind

lemma observe_row_ent (tag : A → G) (P : Labelled A) (m : ℕ) :
    (sumLaw tag P (m+1)).Hcond (fun x => x) Prod.snd +
      (observe tag P m).law.Hcond (fun x => x) Prod.snd =
      P.law.Hcond (fun x => x) Prod.snd + (sumLaw tag P m).Hcond (fun x => x) Prod.snd := by
  rw [sumLaw_succ]
  dsimp only [observe]
  let R := P.law
  let Q := sumLaw tag P m
  let Z := R.tensorP Q
  let Y := sumPlus tag P m
  let X := rowPlus tag P m
  have hf {α β : Type} [Fintype α] [Fintype β] (P : Law (α × β)) :
      P.Hcond (fun x => x) Prod.snd = P.entropy - P.H Prod.snd := by
    have h := Hcond_function P (fun x => x) Prod.snd
    rw [H_self] at h; exact h
  simp_rw [hf]
  have hx : Z.H X = Z.entropy :=
    (H_partition Z (X:=X) (Y:=fun x => x) (fun a b => (rowPlus_inj tag P m).eq_iff)).trans (H_self Z)
  have hz : (Z.send Y).H Prod.snd = P.law.H Prod.snd + Q.H Prod.snd := by
    rw [H_send]; refine Eq.trans ?_ (H_tensorP R Q Prod.snd Prod.snd)
    apply H_partition
    intro x y
    simp only [Y,sumPlus,appendOne,cons_part,Prod.mk.injEq]
  change ((Z.send Y).entropy - (Z.send Y).H Prod.snd)+((Z.send X).entropy - (Z.send X).H Prod.snd) = _
  rw [hz,H_send]
  change (Z.H Y- (R.H Prod.snd+Q.H Prod.snd))+(Z.H X-Z.H Y) = _
  rw [hx,show Z.entropy = _ from entropy_tensorP R Q]
  change _ = (R.entropy-_) + (Q.entropy-_)
  ring

lemma observe_cost (tag : A → G) (hi : Injective tag) (P : Labelled A) (m : ℕ) :
    fundG tag P 1 - fundG tag (observe tag P m) 1 =
      fundG tag P (m+1) - fundG tag P m := by
  rw [I_single tag hi,I_single tag hi,G_as_sum tag P (m+1),G_as_sum tag P m]
  linarith [observe_row_ent tag P m]


private lemma observe_cond (tag : A → G) (P : Labelled A) (m r : ℕ)
    (R : Law Ω) (S : Law Ω') (X : Ω → Letters r (A×P.obs))
    (Y : Ω' → Letters r (G × Letters m P.obs)) (g : Ω' → G) :
    let V := R.tensorP S
    let tag' := tag ∘ Prod.fst (β := P.obs)
    let Y' (x : Ω × Ω') (i : Fin r) := sumPlus tag P m (X x.1 i, Y x.2 i)
    let X' (x : Ω × Ω') (i : Fin r) := rowPlus tag P m (X x.1 i, Y x.2 i)
    R.Hcond X (fun x => (ans tag' X (fun _ => 0) x, ctxt Prod.snd X x)) +
      S.Hcond Y (fun x => (ans Prod.fst Y g x, ctxt Prod.snd Y x)) ≤
      V.Hcond Y' (fun x => (ans Prod.fst Y' (fun x => g x.2) x, ctxt Prod.snd Y' x)) +
      V.Hcond X' (fun x => (ans (tag ∘ Prod.fst) X' (fun _ => 0) x, ctxt Prod.snd X' x)) := by
  intro V tag' Y' X'
  let B (x) := (ans tag' X (fun _ => 0) x, ctxt Prod.snd X x)
  let C (x) := (ans Prod.fst Y g x, ctxt Prod.snd Y x)
  let B' (x) := (ans Prod.fst Y' (fun x => g x.2) x, ctxt Prod.snd Y' x)
  let C' (x) := (ans (tag ∘ Prod.fst) X' (fun _ => 0) x, ctxt Prod.snd X' x)
  let W (x : Ω × Ω') := (B x.1,C x.2)
  have hb1 (x : Ω × Ω') : (B' x).1 = (B x.1).1 + (C x.2).1 := by
    unfold B' B C Y'
    unfold ans tot tag' sumPlus
    simp only [Finset.sum_add_distrib,comp_apply,add_zero,add_assoc]
  have hc1 (x : Ω × Ω') : (C' x).1 = (B x.1).1 := rfl
  have H1 : V.Hcond Y' W ≤ V.Hcond Y' B' := by
    apply Hcond_antitone
    intro x y hh
    have h1 : B x.1 = B y.1 := congrArg (fun v => v.1) hh
    have h2 : C x.2 = C y.2 := congrArg Prod.snd hh
    apply Prod.ext
    · rw [hb1,hb1,h1,h2]
    · funext i
      have h3 := congrFun (congrArg Prod.snd h1) i
      have h4 := congrFun (congrArg Prod.snd h2) i
      change appendOne (_,_) = appendOne (_,_)
      exact congrArg appendOne (Prod.ext h3 h4)
  have H2 : V.Hcond X' (fun x => (Y' x,W x)) ≤ V.Hcond X' C' := by
    refine Hcond_antitone _ _ fun x y hh => ?_
    have h1 : W x=W y := congrArg Prod.snd hh
    have h2 : Y' x=Y' y := congrArg Prod.fst hh
    apply Prod.ext
    · rw [hc1,hc1,show B x.1 = B y.1 from congrArg Prod.fst h1]
    · exact h2
  have Hi : V.Hcond (fun x => (X x.1,Y x.2)) W = V.Hcond (fun x => (X' x,Y' x)) W := by
    unfold Hcond
    congr 1
    apply H_partition
    intro a b
    have HH : (X a.1,Y a.2)=(X b.1,Y b.2) ↔ (X' a,Y' a)=(X' b,Y' b) := by
      simp only [X',Y',funext_iff,Prod.mk.injEq,(rowPlus_inj tag P m).eq_iff,forall_and]
      constructor
      · intro ⟨hh,h⟩; simp [hh,h]
      · tauto
    simp only [Prod.mk.injEq,HH]
  rw [Hcond_chain V X' Y' W] at Hi
  have h := Hcond_tensor R S X Y B C
  change V.Hcond (fun x => (X x.1,Y x.2)) W = _ at h
  change R.Hcond X B+S.Hcond Y C ≤ V.Hcond Y' B'+V.Hcond X' C'
  linarith

lemma observe_save (tag : A → G) (c : G → ℝ) (P : Labelled A) (m r : ℕ) :
    fundK tag c P (m+1) r + fundI tag (observe tag P m) r ≤
      fundI tag P r + fundK tag c P m r := by
  classical
  rw [K_as_sum,K_as_sum]
  let tag' : A × P.obs → G := tag ∘ Prod.fst
  let u0 (_ : Unit) := (0:G)
  let c0 (_ : Unit) := (0:ℝ)
  obtain ⟨R,hR,eR⟩ := (opt_spec r P.law tag' Prod.snd u0 c0).1
  let Q := sumLaw tag P m
  obtain ⟨S,hS,eS⟩ := (opt_spec r Q Prod.fst Prod.snd (fun x => x) c).1
  let D := WordSample r (A × P.obs) Unit
  let E := WordSample r (G × Letters m P.obs) G
  let V := R.tensorP S
  let Y (x : D×E) (i : Fin r) := sumPlus tag P m (x.1.1 i, x.2.1 i)
  let X (x : D×E) (i : Fin r) := rowPlus tag P m (x.1.1 i, x.2.1 i)
  let Ue (x : D×E) := x.2.2
  have Hlaw (i : Fin r) :
      V.send (fun x : D×E => (x.1.1 i,x.2.1 i)) = P.law.tensorP Q := by
    rw [show (fun x : D×E => (x.1.1 i,x.2.1 i)) = _ from rfl]
    have HH := send_tensorP R S (readP Prod.fst i) (readP Prod.fst i)
    rw [hR i,hS i] at HH
    exact HH
  have hY : hasRows (sumLaw tag P (m+1)) V Y := by
    intro i
    rw [sumLaw_succ,show P.law.tensorP (sumLaw tag P m) = _ from (Hlaw i).symm,
      send_send]; rfl
  have hX : hasRows (observe tag P m).law V X := by
    intro i; dsimp only [observe]
    rw [show P.law.tensorP (sumLaw tag P m) = _ from (Hlaw i).symm,send_send]; rfl
  let tag'' : (A × (observe tag P m).obs) → G := tag ∘ Prod.fst
  refine (add_le_add (opt_le_rent _ _ _ c _ V Y Ue hY)
    (opt_le_rent tag'' Prod.snd u0 c0 _ V X (fun _ => ()) hX)).trans ?_
  change _ ≤ opt _ _ tag' _ u0 c0 + opt _ Q _ _ _ _
  rw [← eR,← eS]
  dsimp only []
  unfold rent
  rw [rent_first hX,rent_first hY,rent_first hS,rent_first hR]
  have H := observe_cond tag P m r R S Prod.fst Prod.fst Prod.snd
  have H0 := observe_row_ent tag P m

  have heq : V.Ex (fun a => c (Ue a)) = S.Ex (fun a => c a.2) := by
    dsimp only [V,Ue]
    rw [Ex_tensorP]; exact Ex_const R (S.Ex (fun a => c a.2))
  dsimp only [u0,c0,X,Y,Ue,tag'',tag',V,Q,id_eq,comp_apply] at *
  simp only [Ex_const]
  have hmul := congrArg (fun t : ℝ => (Fintype.card (Fin r):ℝ)*t) H0
  linarith

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Fraction
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Partial refinements -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {V W Y Ω G A : Type} [Fintype A] [Fintype V] [Fintype W] [Fintype G]
    [Fintype Y] [Fintype Ω] [AddCommGroup G]

lemma mix_send (P Q : Law Ω) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (X : Ω → A) :
    (mixture P Q t h0 h1).send X = mixture (P.send X) (Q.send X) t h0 h1 := by
  apply ext_of_Ex; intro f
  simp_rw [mixture_Ex,Ex_send,mixture_Ex]

lemma marked_cond (P Q : Law Ω) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (X : Ω → A) (W : Ω → V) (f : V → Bool)
    (hP : ∀ x, 0 < P x → f (W x) = true)
    (hQ : ∀ x, 0 < Q x → f (W x) = false) :
    (mixture P Q t h0 h1).Hcond X W =
      t*P.Hcond X W+(1-t)*Q.Hcond X W := by
  rw [mixture_eq_through]
  let B := coinP t h0 h1
  let K (b : Bool) := if b then P else Q
  let R := withNext B K
  change (through B K).Hcond X W = _
  have hy (z : Bool × Ω) (hz : 0 < R z) : f (W z.2) = z.1 := by
    obtain ⟨b,x⟩ := z
    change 0 < B b * K b x at hz
    have hx : 0 < K b x := pos_of_mul_pos_right hz (B.nonneg b)
    cases b
    · exact hQ x hx
    · exact hP x hx
  let X' (z : Bool×Ω) := X z.2
  let W' (z : Bool×Ω) := W z.2
  rw [← send_snd_withNext B K,Hcond_send]
  have HH : R.Hcond X' W' = R.Hcond X' (fun z => (z.1, W' z)) := by
    calc
      _ = R.Hcond X' (fun z => (f (W' z),W' z)) :=
        Hcond_right_partition _ _ (fun _ _ => by simp; grind)
      _ = _ := Hcond_congr (X:=X') (fun _ _ => rfl)
        (W:=fun z => (f (W' z),W' z)) fun z hz => by rw [show _=z.1 from hy z hz]
  have H :=
    Hcond_withNext B K (fun _ => X) (fun _ => W)
  change R.Hcond X' W' = _
  rw [HH,show R.Hcond X' _ = _ from H,coinP_Ex]
  rfl

omit [Fintype A] [Fintype V] [Fintype W] in
lemma retag_inj (f : V → W) (hf : Injective f) :
    Injective (retag (A:=A) f) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  simpa only [retag,Prod.mk.injEq,hf.eq_iff] using h

lemma blend_refines (P Q R : Labelled A) (hp : refines P R) (hq : refines Q R)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : refines (blend P Q t h0 h1) R := by
  obtain ⟨u,hu⟩ := hp; obtain ⟨v,hv⟩ := hq
  refine ⟨Sum.elim u v,?_⟩
  dsimp only [blend]
  rw [mix_send,send_send,send_send]
  apply Law.ext; intro a
  rw [mixture_apply]
  dsimp only [retag,Sum.elim_inl,Sum.elim_inr]
  rw [hu,hv]; ring

lemma retag_Hcond (P : Law (A×V)) (f : V→W) (h : Injective f) :
    (P.send (retag f)).Hcond (fun x => x) Prod.snd = P.Hcond (fun x => x) Prod.snd := by
  rw [full_pair,full_pair,Hcond_send]
  apply Hcond_right_partition
  exact fun _ _ => h.eq_iff

lemma blend_H (P Q : Labelled A) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (blend P Q t h0 h1).law.Hcond (fun a => a) Prod.snd =
      t*P.law.Hcond (fun a => a) Prod.snd+(1-t)*Q.law.Hcond (fun a => a) Prod.snd := by
  dsimp only [blend]
  let K := Sum.elim (fun _ : P.obs => true) (fun _ : Q.obs => false)
  rw [marked_cond _ _ t h0 h1 _ _ K, retag_Hcond _ (Sum.inl : P.obs → P.obs ⊕ Q.obs)
    Sum.inl_injective,retag_Hcond _ (Sum.inr : Q.obs → P.obs ⊕ Q.obs) Sum.inr_injective]
  all_goals
    intro x hx
    obtain ⟨y,rfl,_⟩ := (send_pos_iff _ _ _).mp hx
    rfl


lemma retag_trial (n : ℕ) (tag : A → G) (P : Law (WordSample n (A×V) Unit))
    (f : V → W) (h : Injective f) :
    (P.send (upRows n f)).Hcond Prod.fst (packedH n tag W) =
      P.Hcond Prod.fst (packedH n tag V) := by
  rw [Hcond_send]
  have hc (x y : WordSample n (A×V) Unit) :
      packedH n tag W (upRows n f x) = packedH n tag W (upRows n f y) ↔
      packedH n tag V x = packedH n tag V y := by
    simp only [packedH,upRows,ctxt,ans,tot,comp_apply,retag, Prod.mk.injEq,funext_iff,h.eq_iff]
  unfold Hcond
  congr 1
  · refine H_partition _ fun x y => ?_
    have heq : (upRows n f x).1=(upRows n f y).1 ↔ x.1=y.1 := by
      simp only [funext_iff,upRows,ctxt,(retag_inj f h).eq_iff]
    rw [show (Prod.fst x) = x.1 from rfl]
    constructor
    · intro hh
      replace hh := Prod.mk.inj hh
      exact Prod.ext (heq.mp hh.1) ((hc x y).mp hh.2)
    · intro hh
      replace hh := Prod.mk.inj hh
      exact Prod.ext (heq.mpr hh.1) ((hc x y).mpr hh.2)
  · exact H_partition _ hc

lemma retag_trial_rows (n : ℕ) (p : Law (A × V)) (P : Law (WordSample n (A × V) Unit))
    (h : hasRows p P Prod.fst) (f : V → W) :
    hasRows (p.send (retag f)) (P.send (upRows n f)) Prod.fst := by
  intro i; rw [← h i,send_send,send_send]; rfl

lemma exact_rent (n : ℕ) (S : Labelled A) (tag : A → G)
    (P : Law (WordSample n (A×S.obs) Unit)) (h : hasRows S.law P Prod.fst) :
    rent (tag ∘ Prod.fst) Prod.snd (fun _ : Unit => (0:G)) (fun _ => 0) P Prod.fst Prod.snd =
      (n:ℝ) * S.law.Hcond (fun a => a) Prod.snd - P.Hcond Prod.fst (packedH n tag _) := by
  rw [rent,rent_first h, Fintype.card_fin]
  rw [Ex_const,add_zero]; rfl

lemma blend_I (tag : A → G) (P Q : Labelled A) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (n : ℕ) : fundI tag (blend P Q t h0 h1) n ≤ t*fundI tag P n+(1-t)*fundI tag Q n := by
  let u0 (_ : Unit) := (0:G)
  let c0 (_ : Unit) := (0:ℝ)
  obtain ⟨R,hR,eR⟩ := (opt_spec n P.law (tag ∘ Prod.fst) Prod.snd u0 c0).1
  obtain ⟨S,hS,eS⟩ := (opt_spec n Q.law (tag ∘ Prod.fst) Prod.snd u0 c0).1
  let B := blend P Q t h0 h1
  let p := (Sum.inl : P.obs → P.obs ⊕ Q.obs)
  let q := (Sum.inr : Q.obs → P.obs ⊕ Q.obs)
  let T := mixture (R.send (upRows n p)) (S.send (upRows n q)) t h0 h1
  have hT : hasRows (blend P Q t h0 h1).law T Prod.fst := by
    intro i
    unfold T
    rw [mix_send, retag_trial_rows n _ R hR p i, retag_trial_rows n _ S hS q i]
  apply le_trans (opt_le_rent (tag ∘ Prod.fst) Prod.snd u0 c0 _ T _ Prod.snd hT)
  change _ ≤ t*opt n P.law _ _ u0 c0+(1-t)*opt n Q.law _ _ u0 c0
  rw [← eR,← eS]
  dsimp only [u0,c0]
  rw [exact_rent n (blend P Q t h0 h1) tag T hT, exact_rent n P tag R hR,exact_rent n Q tag S hS]
  have hp := Hcond_mixture_ge (R.send (upRows n p)) (S.send (upRows n q)) t h0 h1
    Prod.fst (packedH n tag _)
  rw [retag_trial n tag R p Sum.inl_injective, retag_trial n tag S q Sum.inr_injective] at hp
  rw [blend_H]
  unfold T
  linarith

lemma blend_G1 (tag : A→G) (hi : Injective tag) (P Q : Labelled A)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    fundG tag (blend P Q t h0 h1) 1 = t*fundG tag P 1+(1-t)*fundG tag Q 1 := by
  rw [I_single tag hi, I_single tag hi, I_single tag hi]; exact blend_H P Q t h0 h1

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Search
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Two-order finite refinement search -/
open Set Function Filter
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
set_option maxHeartbeats 600000
open Real
universe u
variable {S : Type u}

namespace Arena
variable (d : Arena S)

lemma H_index (s) {i j} (hi : i ≤ j) (hj : j<d.N) : d.H j s ≤ d.H i s := by
  obtain rfl|h := eq_or_lt_of_le hi
  · exact le_rfl
  · exact (d.BC s h hj).trans (d.LH s _ (by omega))
lemma L_index (s) {i j} (hi : i ≤ j) (hj : j<d.N) : d.L j s ≤ d.L i s := by
  obtain rfl|h := eq_or_lt_of_le hi
  · exact le_rfl
  · exact (d.LH s _ hj).trans (d.BC s h hj)

lemma budget_index (s : S) {i : ℕ} (hi : i < d.N)
    (u a δ η : ℝ) (hu : 0 < u) (ha : 0 < a) (hδ : 0 < δ)
    (hη : δ*exp (2*u/a) ≤ η) :
    ∃ t, d.mov s t ∧ d.topc s-d.topc t ≤ a*η ∧
      (d.found t ∨ u ≤ d.A i s - d.A i t ∨
        (d.topc s-d.topc t)+a*δ ≤ a*(d.H i s-d.L i t)) := by
  classical
  let cost (t : S) := d.topc s-d.topc t
  let Δ t := d.A i s - d.A i t
  let b t := min u (Δ t)
  let goal (t : S) := d.found t ∨ u ≤ Δ t ∨ cost t+a*δ ≤ a*(d.H i s-d.L i t)

  have H (k : ℕ) : ∃ t, d.mov s t ∧ cost t+a*δ ≤ a*δ*exp (2*b t/a) ∧
      (goal t ∨ k*d.rate ≤ Δ t) := by
    induction k with
    | zero =>
      refine ⟨s,d.refl _,?_ ,Or.inr ?_⟩ <;> simp [cost,Δ,b,le_of_lt hu]
    | succ k ih =>
      obtain ⟨t,hst,hc,hk⟩ := ih
      by_cases h : goal t
      · exact ⟨t,hst,hc,Or.inl h⟩
      unfold goal at h
      push Not at h
      have he : 0 < u-Δ t := by linarith [h.2.1]
      let x := min d.rate (u-Δ t)
      have hx : 0 < x := lt_min d.r0 he
      obtain ⟨q,hq,hA,hV⟩ := d.offer t hi h.1 x hx (min_le_left _ _)
      have hT : b t = Δ t := min_eq_right h.2.1.le
      have hQ : Δ t+x ≤ b q := by
        refine le_min ?_ ?_
        · linarith [show x ≤ u-Δ t from min_le_right _ _]
        · dsimp [Δ] <;> linarith
      have hcp : 0 ≤ cost t := sub_nonneg.mpr (d.pay hst)
      have H1 : cost q+a*δ ≤ (cost t+a*δ)*(1+2*x/a) := by
        have HH : a*(d.H i t-d.L i t) ≤ cost t+a*δ :=
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (d.Hs hst hi) _) ha.le).trans h.2.2.le
        have h1 : a*(cost q-cost t) ≤ (cost t+a*δ)* (2*x) := by
          calc
            _ ≤ a*(2*(d.H i t-d.L i t)*x) :=
              mul_le_mul_of_nonneg_left (by unfold cost; linarith) ha.le
            _ = a*(d.H i t-d.L i t)*(2*x) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right HH (by positivity)
        field_simp <;> linarith
      have H2 : exp (2*b t/a) * exp (2*x/a) ≤ exp (2*b q/a) := by
        rw [← exp_add,exp_le_exp,hT]
        field_simp <;> linarith
      have H3 : cost q+a*δ ≤ a*δ*exp (2*b q/a) := by
        apply le_trans H1
        have hxp : 1+2*x/a ≤ exp (2*x/a) := by linarith [add_one_le_exp (2*x/a)]
        apply le_trans (mul_le_mul hc hxp (by positivity) (by positivity))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left H2 (mul_pos ha hδ).le
      refine ⟨q,d.trans hst hq,H3,?_⟩

      rcases le_total d.rate (u-Δ t) with hn|hn
      · have hh : k*d.rate ≤ Δ t := hk.resolve_left (by unfold goal; grind)
        right
        have hh' : x = d.rate := min_eq_left hn
        push_cast
        have H := min_le_right u (Δ q)
        linarith [show b q ≤ Δ q from H]
      · left
        refine Or.inr (Or.inl ?_)
        have hh : x = u - Δ t := min_eq_right hn
        have he : b q ≤ Δ q := min_le_right _ _
        linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / d.rate)
  obtain ⟨t,hst,h1,h2⟩ := H k
  have h3 : goal t :=
    h2.resolve_right (fun hh => by
      have Hr := (div_lt_iff₀ d.r0).mp hk
      unfold Δ at hh; linarith [d.Ahi s i hi,d.Alo t i hi])
  refine ⟨t,hst,?_ ,h3⟩
  have H0 : b t ≤ u := min_le_left _ _
  have H1 : exp (2*b t/a) ≤ exp (2*u/a) := by gcongr
  change cost t ≤ _
  nlinarith [mul_le_mul_of_nonneg_left H1 (mul_pos ha hδ).le,
    mul_le_mul_of_nonneg_left hη ha.le]

/-- Forward search through adjacent blocks [o+i*m,o+(i+1)m). Fully failed blocks consume width. -/
lemma budget_ascending (s : S) (G : S → Prop)
    (o n m : ℕ) (hm : 0 < m) (hn : 0 < n) (hb : o+n*m ≤ d.N)
    (a b δ : ℝ) (ha : 0 < a) (hδ : 1 < n*δ)
    (hstep : ∀ (t) (_h : d.mov s t) i (_hi : i<n), ∃ q, d.mov t q ∧
      ((G q ∧ d.topc t-d.topc q ≤ a*(d.H (o+i*m) t-d.L (o+(i+1)*m-1) q)+b) ∨
        (d.topc t-d.topc q)+a*δ ≤ a*(d.H (o+i*m) t-d.L (o+(i+1)*m-1) q))) :
    ∃ t, d.mov s t ∧ G t ∧ d.topc s-d.topc t ≤ a*(d.H o s-d.L (o+n*m-1) t)+b := by
  let first i := o+i*m
  let last i := o+(i+1)*m-1
  have hF (i) (hi : i < n) : first i < d.N := by dsimp [first]; nlinarith
  have hL (i) (hi : i < n) : last i < d.N := by
    have hb' : o+(i+1)*m ≤ o+n*m := by gcongr; omega
    have hp : 0 < (i+1)*m := Nat.mul_pos (by omega) hm
    dsimp [last]; omega
  have H (k) (hk : k < n) :
      ∃ t, d.mov s t ∧
       ((G t ∧ d.topc s-d.topc t ≤ a*(d.H o s-d.L (last k) t)+b) ∨
         d.topc s-d.topc t+((k:ℝ)+1)*(a*δ) ≤ a*(d.H o s-d.L (last k) t)) := by
    induction k with
    | zero => simpa [last] using hstep s (d.refl s) 0 hk
    | succ k ih =>
      have hk' : k<n := by omega
      obtain ⟨t,hst,HG|hh⟩ := ih hk'
      · refine ⟨t,hst,Or.inl ⟨HG.1,HG.2.trans ?_⟩⟩
        have Hs : d.L (last (k+1)) t ≤ d.L (last k) t :=
          d.L_index _ (by unfold last; gcongr; omega) (hL _ hk)
        gcongr
      obtain ⟨q,hq,hq'⟩ := hstep t hst (k+1) hk
      have he : last k < first (k+1) := by
        have : 0 < m*(k+1) := Nat.mul_pos hm (by omega)
        rw [Nat.mul_comm] at this
        unfold last first; omega
      have h' := mul_le_mul_of_nonneg_left (d.BC t he (hF _ hk)) ha.le
      have hd : 0 ≤ (k+1:ℝ)*(a*δ) := by
        have hp : 0 < δ := by
          have : (0:ℝ) < n := by exact_mod_cast hn
          nlinarith
        positivity
      refine ⟨q,d.trans hst hq,?_⟩
      dsimp only [last,first] at *
      rcases hq' with H1|H1
      · exact Or.inl ⟨H1.1,by linarith [H1.2]⟩
      · right; push_cast <;> linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t,hst,hh|hh⟩ := H k (by omega)
  · exact ⟨t,hst,hh⟩
  exfalso
  have h1 := (d.pay hst)
  have h2 := d.Llo t (last k) (hL k (by omega))
  have hx : o < d.N := by simpa [first] using hF 0 (by omega)
  have h3 := d.Hhi s o hx
  push_cast at hδ
  nlinarith


lemma budget_sub (s : S) (o n : ℕ) (hn : 0<n) (hb : o+n ≤ d.N)
    (u a δ η : ℝ) (hu : 0 < u) (ha : 0 < a) (hδ : 0 < δ)
    (hη : δ*exp (2*u/a) ≤ η)
    (hnδ : 1 < (n:ℝ)*δ) :
    ∃ t, d.mov s t ∧
      (d.found t ∨ u ≤ d.A (o+n-1) s - d.A o t) ∧
      d.topc s-d.topc t ≤ a*(d.H o s-d.L (o+n-1) t)+a*η := by
  let G t := d.found t ∨ u ≤ d.A (o+n-1) s-d.A o t
  have step : ∀ (t) (_h : d.mov s t) i (_hi : i<n), ∃ q, d.mov t q ∧
      ((G q ∧ d.topc t-d.topc q ≤ a*(d.H (o+i) t-d.L (o+i) q)+a*η) ∨
        (d.topc t-d.topc q)+a*δ ≤ a*(d.H (o+i) t-d.L (o+i) q)) := by
    intro t ht i hi
    have hb' : o+i<d.N := by omega
    obtain ⟨q,hq,hA,hQ⟩ := d.budget_index t hb' u a δ η hu ha hδ hη
    refine ⟨q,hq,?_⟩
    have hp := (d.Ls hq hb').trans (d.LH t _ hb')
    have hA' : d.topc t - d.topc q ≤ a*(d.H (o+i) t-d.L (o+i) q)+a*η := by
      nlinarith
    rcases hQ with h|h|h
    · exact Or.inl ⟨Or.inl h,hA'⟩
    · have hl := d.Am q (i:=o) (by omega) hb'
      have hv := d.Am s (i:=o+i) (by omega) (by omega : o+n-1<d.N)
      have hj := d.As ht hb'
      exact Or.inl ⟨Or.inr (by linarith),hA'⟩
    · exact Or.inr h
  have Hstep := d.budget_ascending s G o n 1 (by omega) hn (by simpa)
    a (a*η) δ ha (by linarith)
  simpa only [G,mul_one] using Hstep (by simpa [← add_assoc] using step)

/-- The macro-scale scan goes from right to left through small blocks.
Skip if lower-to-upper width is too large, unless goal encountered. -/
lemma budget_macro (s : S) (o q n : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hb : o+q*n ≤ d.N)
    (u a δ η α ε : ℝ) (hu : 0 < u) (ha : 0 < a) (hδ : 0 < δ)
    (hη : δ*exp (2*u/a) ≤ η) (hnδ : 1 < (n:ℝ)*δ)
    (ha' : 0 < α) (he : 0 < ε) (hb' : 2*(a/α) ≤ 1)
    (hc : (ε+η)*exp (2*(a/α)*q) ≤ 1) (hqu : 1 < (q:ℝ)*u) :
    ∃ t, d.mov s t ∧
      ((d.found t ∧ d.topc s-d.topc t ≤ α+a*(1+η)) ∨
        (d.topc s-d.topc t)+α*ε ≤ α*(d.H o s-d.L (o+q*n-1) t)) := by
  classical
  let l := o+q*n-1
  have hpn : 0 < q*n := Nat.mul_pos hq hn
  have hlo : o ≤ l := by unfold l; omega
  have hl : l<d.N := by unfold l; omega
  have hl' := lt_of_le_of_lt hlo hl
  let x t := d.topc s-d.topc t
  let y t := α*(d.H o s-d.L l t)
  let z := α*(η+ε)
  let β := a/α
  let G t := (d.found t ∧ x t ≤ α+a*(1+η)) ∨ x t + α*ε ≤ y t
  have bpos : 0 < β := div_pos ha ha'
  have zpos : 0 < z := mul_pos ha' (add_pos_of_nonneg_of_pos
    (le_trans (by positivity : 0 ≤ δ*exp (2*u/a)) hη) he)
  have hB : β*α = a := div_mul_cancel₀ a ha'.ne'
  change 2*β ≤ 1 at hb'
  change _*exp (2*β*q) ≤ 1 at hc
  have HI (k : ℕ) (hk : k ≤ q) : ∃ t, d.mov s t ∧
      (G t ∨
        (x t + z ≤ z * exp (2*β*k) ∧ k*u ≤ (1:ℝ) ∧
        ∀ i < o+(q-k)*n, d.A i t ≤ 1 - k*u)) := by
    induction k with
    | zero =>
      refine ⟨s,d.refl _,Or.inr ⟨by simp [x],by simp,?_⟩⟩
      intro i hi; have HH : i<d.N := lt_of_lt_of_le (by simpa using hi) hb
      simpa using d.Ahi s i HH
    | succ k ih =>
      obtain ⟨t,hst,ht|⟨ht,hv,hA⟩⟩ := ih (by omega)
      · exact ⟨t,hst,Or.inl ht⟩
      let b := o+(q-(k+1))*n
      have h1 : b+n=o+(q-k)*n := by
        have H1 : q-k=q-(k+1)+1 := by omega
        unfold b; rw [H1,add_mul]; omega
      have h2 : b+n ≤ o+q*n := by rw [h1]; gcongr; omega
      obtain ⟨t',htt',hg,hw⟩ := d.budget_sub t b n hn (h2.trans hb) u a δ η hu ha hδ hη hnδ
      have hx := d.trans hst htt'
      refine ⟨t',hx,?_⟩
      have hy1 : b+n-1 ≤ l := by dsimp only [l]; omega
      have hb0 : o ≤ b := Nat.le_add_right _ _
      have hy2 : o ≤ b+n-1 := by omega
      have hl2 := lt_of_le_of_lt hy1 hl
      have hl3 : b ≤ b+n-1 := by omega
      have hl4 := lt_of_le_of_lt hl3 hl2
      have hw' : x t' - x t ≤ a*(d.H o s-d.L l t')+a*η := by
        have hA : d.H b t ≤ d.H o s := le_trans (d.Hs hst hl4) (d.H_index s hb0 hl4)
        have hL := d.L_index t' hy1 hl
        unfold x
        nlinarith [hw]
      rcases hg with hh|hh
      · have hE : exp (2*β*k) ≤ exp (2*β*q) := by
          gcongr; omega
        have hv : z*exp (2*β*q) ≤ α := by
          unfold z; nlinarith [mul_le_mul_of_nonneg_left hc ha'.le]
        have hT : x t ≤ α := by nlinarith
        exact Or.inl (Or.inl ⟨hh,by nlinarith [d.Hhi s o hl',d.Llo t' l hl]⟩)
      by_cases H : x t'+α*ε ≤ y t'
      · exact Or.inl (Or.inr H)
      have hy : y t' ≤ x t'+α*ε := le_of_not_ge H

      have hrec : (x t'+z)*(1-β) ≤ (x t+z) := by
        unfold y at hy
        unfold z
        have Hh := mul_le_mul_of_nonneg_left hy bpos.le

        simp only [mul_add, ← mul_assoc,hB] at Hh
        have h3 (c : ℝ) : β*(α*c) = a*c := by rw [← mul_assoc,hB]
        nlinarith [h3 (η+ε)]
      have hxp : x t'+z ≥ 0 := by have H := d.pay hx; unfold x; linarith

      have hiter : (x t'+z) ≤ z * exp (2*β*(k+1)) := by
        have hg : 1 ≤ (1-β)*exp (2*β) := by
          have h := Real.add_one_le_exp (2*β)
          nlinarith
        apply le_trans (b:=(z*exp (2*β*k))*exp (2*β))
        · have HH := mul_le_mul_of_nonneg_right (hrec.trans ht) (exp_nonneg (2*β))
          exact le_trans (by
            rw [mul_assoc]; exact le_mul_of_one_le_right hxp hg) HH
        · rw [mul_assoc,← exp_add]
          apply le_of_eq; ring_nf
      refine Or.inr ⟨by push_cast; exact hiter,?_,?_⟩
      · have H := hA (b+n-1) (by omega)
        have H1 := d.Alo t' b hl4
        push_cast <;> linarith
      · intro i hi
        have H := hA (b+n-1) (by omega)
        change i < b at hi
        have H1 := d.Am t' hi.le hl4
        push_cast <;> linarith
  obtain ⟨t,hst,h|h⟩ := HI q le_rfl
  · exact ⟨t,hst,h⟩
  · exfalso
    linarith [h.2.1]

lemma complete_search (s : S) (N q n : ℕ) (hn : 0<n) (hq : 0<q)
    (hN : 0<N) (hb : N*(q*n) ≤ d.N)
    (u a δ η α ε : ℝ) (hu : 0 < u) (ha : 0 < a) (hδ : 0 < δ)
    (hη : δ*exp (2*u/a) ≤ η) (hnδ : 1 < (n:ℝ)*δ)
    (ha' : 0 < α) (he : 0 < ε) (hb' : 2*(a/α) ≤ 1)
    (hc : (ε+η)*exp (2*(a/α)*q) ≤ 1) (hqu : 1 < (q:ℝ)*u) (ht : 1 < (N:ℝ)*ε) :
    ∃ t, d.mov s t ∧ d.found t ∧ d.topc s-d.topc t ≤ 2*α+a*(1+η) := by
  let m := q*n
  have hm : 0 < m := Nat.mul_pos hq hn
  obtain ⟨t,hst,hd,hH⟩ := d.budget_ascending s d.found 0 N m hm hN
    (by simpa using hb) α (α+a*(1+η)) ε ha' ht (by
    intro t hst i hi
    simp only [zero_add]
    have h1 : i*m+m ≤ d.N := by
      rw [show i*m+m=(i+1)*m by ring]
      exact le_trans (Nat.mul_le_mul_right m hi) hb
    obtain ⟨t',h',hH⟩ :=
      d.budget_macro t (i*m) q n hn hq h1 u a δ η α ε hu ha hδ hη hnδ ha' he hb' hc hqu
    rw [show (i+1)*m=i*m+q*n by dsimp [m]; ring]
    refine ⟨t',h',?_⟩
    rcases hH with h|h
    · left
      have hh : i*m ≤ i*m+m-1 := by omega
      have hk : i*m+m-1 < d.N := by omega
      have ht : d.L (i*m+m-1) t' ≤ d.H (i*m) t := (d.Ls h' hk).trans
        ((d.L_index t hh hk).trans (d.LH _ _ (by omega)))
      exact ⟨h.1,h.2.trans (le_add_of_nonneg_left (mul_nonneg ha'.le (sub_nonneg.mpr ht)))⟩
    · exact Or.inr h)
  refine ⟨t,hst,hd,?_⟩
  have hh : 0<N*m := Nat.mul_pos hN hm
  have hh' : N*m ≤ d.N := hb
  have h1 := d.Hhi s 0 (by omega)
  have h2 := d.Llo t (0+N*m-1) (by omega)
  nlinarith

end Arena
end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Schedule
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Using the refinement search -/

open Function Filter Set
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real

private lemma any_above {f : ℕ → ℝ} {k : ℕ} (a : ℝ)
    (h : k*a < ∑ i ∈ Finset.range k, f i) :
    ∃ i < k, a < f i := by
  by_contra! hh
  have he : ∑ i ∈ Finset.range k, f i ≤ ∑ i ∈ Finset.range k, a :=
    Finset.sum_le_sum fun i hi => hh i (Finset.mem_range.mp hi)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  linarith

private lemma exists_offer (k m : ℕ) (hkm : k ≤ m) (hmp : 0 < m)
    (d c : ℕ → ℝ) (τ p : ℝ) (hT : 0 < τ) (hp : 0 ≤ p)
    (h : τ < ∑ i ∈ Finset.range k, d i) (h1 : ∑ i ∈ Finset.range k, c i = τ*p)
    (hg : ∀ i, 0 ≤ c i) :
    ∃ i < k, τ/(2*m) ≤ d i ∧ c i ≤ 2*p*d i := by
  have hpos : (0:ℝ) < m := by exact_mod_cast hmp
  let v := τ/(2*m)
  have hv : 0 ≤ v := by unfold v; positivity
  have HH : k*v ≤ τ/2 := calc
    _ ≤ (m:ℝ)*v := by gcongr
    _ = τ/2 := by unfold v; field_simp
  obtain hs|hs := eq_or_lt_of_le hp
  · obtain ⟨i,hi,hb⟩ := any_above v (f:=d) (k:=k) (by linarith)
    refine ⟨i,hi,hb.le,?_⟩
    have he := Finset.single_le_sum (fun i (_ : i ∈ Finset.range k) => hg i)
      (Finset.mem_range.mpr hi)
    rw [← hs] at h1 ⊢
    linarith
  obtain ⟨i,hi,hb⟩ := any_above v (f:=fun i => d i - c i/(2*p)) (k:=k) (by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div,h1]
    rw [show τ*p/(2*p)=τ/2 by field_simp]
    linarith)
  have hn : 0 ≤ c i/(2*p) := by have := hg i; positivity
  refine ⟨i,hi,le_of_lt (by linarith),?_⟩
  have hI : c i/(2*p) ≤ d i := by linarith
  have he := (div_le_iff₀ (show 0 < 2*p by positivity)).mp hI
  linarith

namespace Schedule
lemma loss_pos (w : Schedule) : 0 < w.loss := by
  have H := lt_of_lt_of_le (mul_pos w.d0 (exp_pos _)) w.heta
  unfold loss; nlinarith [w.hα,w.a0]
end Schedule

variable {A G : Type} [Fintype A] [Fintype G] [AddCommGroup G]

lemma offer_at (tag : A→G) (hi : Injective tag) (c : G→ℝ) (s : Labelled A)
    (D F : ℝ) (hd : 0 < D) (hf : 0 < F) (r l u M : ℕ) (hl : l ≤ u) (hu : u ≤ M)
    (hm : 0 < M) (hno : F+fundK tag c s l r < fundK tag c s u r)
    (x : ℝ) (hx : 0 < x) (hb : x ≤ F/D/(2*M)) :
    ∃ t, refines t s ∧
      x ≤ fundI tag s r / D - fundI tag t r / D ∧
      F/D * (fundG tag s 1 / D - fundG tag t 1 / D) ≤
        2*(fundG tag s u/D-fundG tag s l/D)*x := by
  let g n := fundG tag s n/D
  let a t := fundI tag t r/D
  let τ := F/D
  let T m := observe tag s (l+m)
  let k := u-l
  let f m := a s - a (T m)
  let b m := τ*(fundG tag s 1/D - fundG tag (T m) 1 / D)
  let K n := fundK tag c s n r
  have hg : Monotone g := fun i j hh => div_le_div_of_nonneg_right
    (fundG_mono tag s hh) hd.le
  have hτ : 0 < τ := div_pos hf hd
  have h1 : τ < ∑ i ∈ Finset.range k, f i := by
    have hc (i : ℕ) : K (l+(i+1))/D-K (l+i)/D ≤ f i := by
      have hh := observe_save tag c s (l+i) r
      unfold K f a T; rw [← sub_div, ← sub_div,← Nat.add_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    refine lt_of_lt_of_le ?_ (Finset.sum_le_sum (fun i _ => hc i))
    rw [Finset.sum_range_sub (fun i => K (l+i)/D)]
    unfold k τ K
    rw [Nat.add_zero,Nat.add_sub_of_le hl, ← sub_div]
    gcongr; linarith
  have heq (i : ℕ) : b i = τ*(g (l+(i+1))-g (l+i)) := by
    unfold b g T
    rw [← sub_div,observe_cost tag hi s (l+i),← sub_div,Nat.add_assoc]
  have h2 : ∑ i ∈ Finset.range k, b i = τ*(g u-g l) := by
    simp_rw [heq,← Finset.mul_sum]
    rw [Finset.sum_range_sub (fun i => g (l+i))]
    simp only [k,Nat.add_sub_of_le hl,Nat.add_zero]
  obtain ⟨i,hh,hI,hJ⟩ := exists_offer k M (by omega) hm f b τ (g u-g l)
    hτ (sub_nonneg.mpr (hg hl)) h1 h2 (by
      intro i; rw [heq]; exact mul_nonneg hτ.le (sub_nonneg.mpr (hg (by omega))))
  have hX : x ≤ f i := le_trans hb hI
  have Hf : 0 < f i := lt_of_lt_of_le hx hX
  let y := x/f i
  have hy0 : 0 ≤ y := (div_pos hx Hf).le
  have hy1 : y ≤ 1 := (div_le_one Hf).mpr hX
  refine ⟨blend (T i) s y hy0 hy1,
    blend_refines _ _ _ (observe_refines _ _ _) (refines_refl s) _ _ _, ?_,?_⟩
  · have hh := blend_I tag (T i) s y hy0 hy1 r
    have hi := div_le_div_of_nonneg_right hh hd.le
    have He : y*f i=x := div_mul_cancel₀ _ Hf.ne'
    unfold f a at He; rw [add_div,mul_div_assoc,mul_div_assoc] at hi
    linarith
  · rw [blend_G1 tag hi _ _ _]
    change τ*_ ≤ 2*(g u-g l)*x
    calc
      _ = y*b i := by unfold b; ring
      _ ≤ y*(2*(g u-g l)*f i) := mul_le_mul_of_nonneg_left hJ hy0
      _ = _ := by rw [mul_left_comm,show y*f i=x from div_mul_cancel₀ _ Hf.ne']

/-- Reach a long, low-cost block length. -/
theorem reach (tag : A → G) (hi : Injective tag) (c : G → ℝ) (_hc0 : ∀ x, 0 ≤ c x)
    (S : Labelled A) (D F : ℝ) (hd : 0 < D) (hf : 0 < F) (B : Schedule)
    (m : ℕ) (l u r : ℕ → ℕ) (hm : 0 < m)
    (hl : ∀ i, i < B.size → l i ≤ u i ∧ u i ≤ m)
    (hp : ∀ i j, i < j → j < B.size → u j ≤ l i ∧ r i ≤ r j)
    (hG : ∀ i, i<B.size → fundG tag S (u i) ≤ D)
    (hI : ∀ i, i<B.size → fundI tag S (r i) ≤ D) :
    ∃ T, refines T S ∧ fundG tag S 1 - fundG tag T 1 ≤ B.loss*D*D/F ∧
      ∃ i, i < B.size ∧ fundK tag c T (u i) (r i) ≤ F+fundK tag c T (l i) (r i) := by
  let Ω := {p // refines p S}
  let τ := F/D
  have hτ : 0 < τ := div_pos hf hd
  let g (i : ℕ) (x : Ω) := fundG tag x.val i / D
  let a (i : ℕ) (x : Ω) := fundI tag x.val (r i) / D
  let v : Arena Ω :=
    { N := B.size
      mov := fun s t => refines t.val s.val
      refl := fun s => refines_refl _
      trans := fun h1 h2 => refines_trans h2 h1
      topc := fun x => τ*g 1 x
      pay := fun {x y} hh => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (G_anti tag hh 1) hd.le) hτ.le
      A := a
      Alo := fun s i _ => div_nonneg (opt_nonneg _ s.val.law (tag ∘ Prod.fst) Prod.snd
        (fun _ : Unit => 0) (fun _ => 0) (fun _ => le_refl _)) hd.le
      Ahi := fun s i hi => (div_le_one hd).mpr ((I_anti tag s.property _).trans (hI i hi))
      Am := fun s {i j} hij hj => by
        obtain h|h := eq_or_lt_of_le hij
        · subst i; exact le_rfl
        · exact div_le_div_of_nonneg_right (fundI_mono tag _ (hp i j h hj).2) hd.le
      As := fun {x y} h _ _ => div_le_div_of_nonneg_right (I_anti _ h _) hd.le
      L := fun i => g (l i)
      H := fun i => g (u i)
      Llo := fun s i h => div_nonneg (show 0 ≤ fundG tag s.val (l i) from Hcond_nonneg _ _ _) hd.le
      Hhi := fun s i hi => (div_le_one hd).mpr ((G_anti tag s.property _).trans (hG i hi))
      LH := fun s i h => div_le_div_of_nonneg_right (fundG_mono _ _ (hl i h).1) hd.le
      BC := fun s {i j} h hb => div_le_div_of_nonneg_right (fundG_mono _ _ (hp i j h hb).1) hd.le
      Ls := fun {s t} h i _ => div_le_div_of_nonneg_right (G_anti _ h _) hd.le
      Hs := fun {s t} h i _ => div_le_div_of_nonneg_right (G_anti _ h _) hd.le
      found := fun s => ∃ i, i < B.size ∧ fundK tag c s.val (u i) (r i) ≤ F +
        fundK tag c s.val (l i) (r i)
      rate := τ/(2*m)
      r0 := by have : (0:ℝ) < m := by exact_mod_cast hm
               positivity
      offer := by
        intro s i hb h x hx hx'
        obtain ⟨Q,hQ,h1,h2⟩ := offer_at tag hi c s.val D F hd hf (r i) (l i) (u i)
          m (hl i hb).1 (hl i hb).2 hm (lt_of_not_ge (fun hh => h ⟨i,hb,hh⟩)) x hx hx'
        exact ⟨⟨Q,refines_trans hQ s.property⟩,hQ,h1,by rwa [← mul_sub]⟩ }
  obtain ⟨t,ht,hc,hP⟩ :=
    v.complete_search ⟨S,refines_refl S⟩ B.N B.q B.n B.n0 B.q0 B.N0 le_rfl
      B.u B.a B.δ B.η B.α B.ε B.u0 B.a0 B.d0 B.heta B.hn B.hα B.hε B.hβ B.hc B.hq B.ht
  refine ⟨t.val,t.property,?_,hc⟩
  change F/D * (fundG tag S 1 / D) - F/D*(fundG tag t.val 1 / D) ≤ B.loss at hP
  field_simp at *

  linarith

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Params
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Choice of entropy parameters

Here j tends to infinity, d=2^j. We take h a power of two, comparable with log j. -/
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress.Params
open Real
lemma ell_tendsto : Tendsto ell atTop atTop := by
  refine tendsto_atTop.2 fun l => ?_
  filter_upwards [eventually_ge_atTop (2^(2^l*1000))] with j hj
  have h := Nat.le_log_of_pow_le (by omega : 1 < 2) hj
  apply Nat.le_log_of_pow_le (by omega : 1 < 2)
  change 2^l ≤ Nat.log 2 j / 1000
  omega

lemma slow_tendsto : Tendsto slow atTop atTop := by
  refine tendsto_atTop_mono (f:=ell) ?_ ell_tendsto
  intro j
  exact (Nat.lt_two_pow_self).le

lemma wide_tendsto : Tendsto wide atTop atTop := by
  refine tendsto_atTop_mono (f:=slow) ?_ slow_tendsto
  intro j
  exact Nat.le_of_lt (Nat.lt_two_pow_self)

lemma evt_slow : ∀ᶠ j : ℕ in atTop,
    2^(1000*slow j) ≤ j ∧ j < 2^(3000*slow j) := by
  filter_upwards [eventually_ge_atTop (2^1000)] with j hj
  have h := Nat.le_log_of_pow_le (by omega : 1 < 2) hj
  have hp := (show 0 < Nat.log 2 j/1000 by omega)
  have h1 : 2^ell j ≤ Nat.log 2 j/1000 := Nat.pow_log_le_self 2 hp.ne'
  have hx := slow_pos j
  have h2 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Nat.log 2 j/1000)
  change _ < 2^(ell j+1) at h2
  rw [pow_succ] at h2
  change _ < slow j *2 at h2
  change slow j ≤ _ at h1
  constructor
  · apply le_trans (b:=2^(Nat.log 2 j)) ?_ (Nat.pow_log_le_self 2 (by have := pow_pos_nat 1000; omega))
    apply Nat.pow_le_pow_right (by omega)
    omega
  · apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega : 1 < 2) j)
    apply Nat.pow_le_pow_right (by omega)
    omega

lemma eventually_pow_small (n : ℕ) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C*(j:ℝ)^n ≤ 2^j := by
  have H := (tendsto_pow_const_div_const_pow_of_one_lt n (show (1:ℝ)<2 by norm_num)).const_mul C
  rw [mul_zero] at H
  filter_upwards [H.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with j hj
  apply le_of_lt
  apply (div_lt_one (by positivity : (0:ℝ)<2^j)).mp
  rw [mul_div_assoc]
  exact hj

lemma eventually_pow_small_slow (n : ℕ) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C*(slow j:ℝ)^n ≤ 2^slow j :=
  slow_tendsto.eventually (eventually_pow_small n C)

lemma nat_pow_small_slow (n C : ℕ) :
    ∀ᶠ j in atTop, C * (slow j)^n ≤ wide j := by
  filter_upwards [eventually_pow_small_slow n C] with j hj
  unfold wide; exact_mod_cast hj


lemma wide_le_j : ∀ᶠ j : ℕ in atTop, wide j ≤ j := by
  filter_upwards [evt_slow] with j ⟨hj,h'⟩
  exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hj
lemma ell_le_h (j : ℕ) : ell j ≤ slow j := Nat.le_of_lt Nat.lt_two_pow_self
lemma h_le_wide (j : ℕ) : slow j ≤ wide j := Nat.le_of_lt Nat.lt_two_pow_self
lemma slow_le_j : ∀ᶠ j in atTop, slow j ≤ j := wide_le_j.mono fun j h => (h_le_wide j).trans h

lemma base_le_cap (j : ℕ) : base j ≤ cap j := by
  unfold base cap capE wide
  apply Nat.pow_le_pow_right (by omega)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  omega

lemma cap_power : ∀ᶠ j : ℕ in atTop, 64*capE j ≤ j := by
  filter_upwards [evt_slow] with j hj
  apply le_trans (b:=2^(1000*slow j)) _ hj.1
  unfold capE
  rw [show 64 = 2^6 by norm_num]
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have := slow_pos j; omega

lemma below_base (n : ℕ) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C * (j:ℝ)^n ≤ base j := by
  obtain ⟨k,hk⟩ := exists_nat_gt C
  filter_upwards [evt_slow, wide_tendsto.eventually (eventually_ge_atTop (max k (4000*n+2)))] with j ⟨hj,h1⟩ h2
  apply le_trans (b:=(k:ℝ)*(j:ℝ)^n) (mul_le_mul_of_nonneg_right hk.le (by positivity))
  suffices H : k*j^n ≤ base j by exact_mod_cast H
  have hk1 : k ≤ wide j := le_trans (le_max_left _ _) h2
  apply le_trans (b:= (2^k)*(2^(3000*slow j))^n) (Nat.mul_le_mul
    (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left h1.le n))
  unfold base
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have hx : 4000*n+2 ≤ wide j := le_trans (le_max_right _ _) h2
  nlinarith [h_le_wide j]

lemma t_expr : ∀ᶠ j : ℕ in atTop,
    sLen j * (slow j)^6 = 2^j ∧ 4*sSeg j = sLen j := by
  filter_upwards [evt_slow] with j ⟨h,_⟩
  have h1 := Nat.lt_two_pow_self (n:=1000*slow j)
  have h2 := ell_le_h j
  have h3 := slow_pos j
  constructor
  · unfold sLen slow
    rw [← pow_mul,← pow_add]
    congr 1; omega
  · unfold sSeg sLen
    rw [show 4=2^2 by norm_num,← pow_add]
    congr 1; omega


lemma searchSched_loss (j : ℕ) (hj : 4 ≤ slow j) :
    (searchSched j hj).loss ≤ 66/(slow j:ℝ)^2 := by
  let h : ℝ := slow j
  have hp : 4 ≤ h := by dsimp only [h]; exact_mod_cast hj
  change 2*(32/h^2)+1/h^3*(1+exp (-2*h)) ≤ 66/h^2
  have HH : exp (-2*h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have : (0:ℝ) < h := by linarith
  field_simp; ring_nf at HH ⊢; nlinarith


lemma index_budgets :
    ∀ᶠ j : ℕ in atTop, ∀ i, levelHigh j i ≤ capE j ∧ 6*ell j+3+levelHigh j i ≤ j := by
  filter_upwards [wide_tendsto.eventually (eventually_ge_atTop 8),cap_power] with j h wj
  let w := wide j
  have hp : 8 ≤ w := h
  have hm : nSched j = w^16 := by
    unfold nSched w wide
    rw [← pow_mul]; congr 1; omega
  have hc : capE j = w^64 := by
    unfold capE w wide
    rw [← pow_mul]; congr 1; omega
  have hb : mSched j ≤ 2*w^34 := by
    rw [mSched,hm,qSched]
    calc
      _ ≤ w^16*(2*w^2*w^16) := by
        have H : slow j ≤ w := h_le_wide j
        gcongr
      _ = _ := by ring
  have hhE : 6*ell j+3 ≤ capE j := by
    have hg : ell j ≤ w := (ell_le_h j).trans (h_le_wide j)
    rw [hc]
    have hh : w^2 ≤ w^64 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  intro i
  have hx : levelHigh j i ≤ capE j := by
    have H1 : mSched j-i ≤ 2*w^34 := le_trans (by omega) hb
    change w^2+4*w*(mSched j-i)+3*w ≤ _
    rw [hc]
    have h₁ : w ≤ w^35 := by
      exact le_trans (by rw [pow_one] : w ≤ w^1) (Nat.pow_le_pow_right (by omega) (by omega))
    have h₂ : w^2 ≤ w^35 := Nat.pow_le_pow_right (by omega) (by omega)
    have h₃ : 16*w^35 ≤ w^64 := by
      have H : 16 ≤ w^29 := le_trans (b:=w^2) (by nlinarith)
        (Nat.pow_le_pow_right (by omega) (by omega))
      apply le_trans (Nat.mul_le_mul_right (w^35) H)
      rw [← pow_add]
    calc
      _ ≤ w^2+4*w*(2*w^34)+3*w := by gcongr
      _ ≤ 16*w^35 := by
        rw [show 4*w*(2*w^34)=8*w^35 by ring]; omega
      _ ≤ _ := h₃
  exact ⟨hx,by omega⟩

lemma array_spec :
    ∀ᶠ j : ℕ in atTop,
    3*sSeg j ≤ sLen j ∧ cap j ≤ sSeg j ∧
    cap j ≤ 2^j ∧
    (∀ i, stepLow j i ≤ stepHigh j i ∧ stepHigh j i ≤ cap j ∧
      2*stepRows j i * stepLow j i = sSeg j ∧
      long j ≤ (stepRows j i:ℝ) * stepHigh j i ∧
      base j ≤ stepLow j i) ∧
    (∀ i k, i < k → k < mSched j →
      stepHigh j k ≤ stepLow j i ∧ stepRows j i ≤ stepRows j k) := by
  filter_upwards [index_budgets,t_expr,nat_pow_small_slow 1 10,
    slow_tendsto.eventually (eventually_ge_atTop 4),cap_power] with j heq ht hw hs hj
  have h1 : 6*ell j+2+capE j ≤ j := by
    have H0 : 6*ell j ≤ levelHigh j 0 := by
      unfold levelHigh levelLow; rw [pow_one] at hw
      have H := ell_le_h j; omega
    have h2 := heq 0
    have hh := pow_pos_nat (64*slow j); change 0 < capE j at hh
    omega
  refine ⟨by omega,?_,?_ ,?_,?_⟩
  · apply Nat.pow_le_pow_right (by omega)
    omega
  · apply Nat.pow_le_pow_right (by omega)
    omega
  · intro i
    have hp := heq i
    have hlow : levelLow j i ≤ levelHigh j i := by unfold levelHigh; omega
    refine ⟨Nat.pow_le_pow_right (by omega) hlow,Nat.pow_le_pow_right (by omega) hp.1,?_,?_,?_⟩
    · unfold stepLow stepRows sSeg
      nth_rw 1 [show 2 = 2^1 by rfl]
      rw [← pow_add,← pow_add]; congr 1; omega
    · unfold long height stepRows stepHigh
      push_cast
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      unfold levelHigh at *
      rw [pow_one] at hw
      have hh := ell_le_h j
      omega
    · unfold base stepLow
      apply Nat.pow_le_pow_right (by omega)
      unfold levelLow; omega
  intro i k hi hk
  have h1 : levelHigh j k ≤ levelLow j i := by
    unfold levelHigh levelLow
    have h2 : mSched j-k+1 ≤ mSched j-i := by omega
    nlinarith
  constructor
  · exact Nat.pow_le_pow_right (by omega) h1
  · unfold stepRows
    apply Nat.pow_le_pow_right (by omega)
    unfold levelHigh at h1; omega

lemma big_t_real :
    ∀ᶠ j : ℕ in atTop,
      height j = 4*(sSeg j:ℝ)*(slow j:ℝ)^6 ∧
      (cap j:ℝ)^4 ≤ height j := by
  filter_upwards [t_expr,cap_power] with j h h'
  constructor
  · have H : 2^j = 4*sSeg j*slow j^6 := by rw [h.2,h.1]
    unfold height
    exact_mod_cast H
  · have H1 : cap j^4 ≤ (2:ℕ)^j := by
      rw [cap, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    unfold height
    exact_mod_cast H1

end FourierLLogL.Compress.Params

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_ThinChoice
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Thinning to exact row marginals -/
open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A B Ω ι κ : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Ω] {n r : ℕ}

private lemma perm_uniform (x : B) :
    (uniform (Equiv.Perm B)).send (fun e => e x) = letI : Nonempty B := ⟨x⟩; uniform B := by
  have : Nonempty B := ⟨x⟩
  let R := uniform (Equiv.Perm B)
  let W := R.send (fun e => e x)
  have he (a b : B) : W a = W b := by
    classical
    let f := Equiv.swap a b
    have hh (e : Equiv.Perm B) : (e x=a) ↔ (f*e) x=b := by
      change _ ↔ f (e x) = _
      rw [← show f a = b from Equiv.swap_apply_left _ _, f.injective.eq_iff]
    unfold W; rw [send_apply,send_apply,prob_eq,prob_eq]
    exact Fintype.sum_equiv (Equiv.mulLeft f) _ _ fun i => by
      change _ = if (f*i) x=b then _ else _
      split_ifs <;> simp_all only
      all_goals first | rfl | exact False.elim (by grind)
  apply Law.ext
  intro a
  have hh (w : B) := he w a
  have H := W.total
  simp_rw [hh, Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  change W a = _
  rw [uniform_apply]
  field_simp
  linarith

private lemma count_frac (s : Finset (Fin n)) (hn : 0 < n) :
    0 ≤ (s.card:ℝ)/n ∧ (s.card:ℝ)/n ≤ 1 := by
  have hp : (0:ℝ)< n := by exact_mod_cast hn
  constructor
  · positivity
  · apply (div_le_one hp).mpr
    exact_mod_cast (by simpa using Finset.card_le_univ s : s.card ≤ n)

/-- Sampling rule for the realized set of tagged input blocks. -/
lemma choose_tickets (r n : ℕ) (hr : 0 < r) (hn : 0 < n) (s : Finset (Fin n)) :
    ∃ k : Law (Ticket r n), ∀ (j : Fin r) (f : Fin n → ℝ),
      k.Ex (gain j f) = if r ≤ s.card then (∑ i ∈ s, f i)/n else 0 := by
  classical
  by_cases hs : r ≤ s.card
  · have he : r ≤ Fintype.card s := by simpa using hs
    have : Nonempty s := Fintype.card_pos_iff.mp (lt_of_lt_of_le hr he)
    let t := (s.card:ℝ)/n
    let g : Fin r ↪ s := (Fin.castLEEmb he).trans (Fintype.equivFin _).symm.toEmbedding
    let T (f : Equiv.Perm s) : Ticket r n :=
      some ((g.trans f.toEmbedding).trans (Embedding.subtype _))
    refine ⟨mixture ((uniform (Equiv.Perm s)).send T) (point none) t
      (count_frac _ hn).1 (count_frac _ hn).2,?_⟩
    intro j f
    rw [ite_eq_left hs, mixture_Ex,Ex_point,Ex_send]
    dsimp only [gain,T]
    let F (x : s) := f x

    change t*(uniform (Equiv.Perm s)).Ex (fun i => F (i (g j))) + _*0 = _
    have h : (uniform (Equiv.Perm s)).Ex (fun i => F (i (g j))) = (uniform s).Ex F := by
      have H := Ex_send (uniform (Equiv.Perm s)) (fun i => i (g j)) F
      rw [perm_uniform] at H
      exact H.symm
    rw [h]
    unfold t Ex F
    have hh : 0 < (s.card:ℝ) := by exact_mod_cast lt_of_lt_of_le hr hs
    simp only [uniform_apply,← Finset.mul_sum,mul_zero,add_zero, Fintype.card_coe,
      Finset.univ_eq_attach,Finset.sum_attach]
    field_simp
  · refine ⟨point none,fun j f => ?_⟩
    rw [ite_eq_right hs,Ex_point]; rfl

lemma tag_test (p q : Law A) (f : A → ℝ) :
    p.Ex (fun x => (tagChance p q x).Ex (fun b : Bool => if b then f x else 0)) =
      ∑ x, min (p x) (q x) * f x := by
  unfold tagChance
  simp_rw [coinP_Ex]
  simp only [Bool.false_eq_true, ↓reduceIte,mul_zero,add_zero,Ex,← mul_assoc,
    (ratio_bounds (p _) (q _) (p.nonneg _) (q.nonneg _)).2.2]

/-- Build a channel from the underlying input to the rejection/selected rows. -/
lemma thin_sampler (r n : ℕ) (hr : 0 < r) (hn : n=2*r) (P : Law Ω) (q : Law A)
    (X : Ω → Fin n → A) (ε : ℝ)
    (hε : ∀ i, ((P.send fun x => X x i).tv q) ≤ ε) :
    ∃ (k : Ω → Law (Ticket r n)),
      let R := P.withNext k
      R.prob (fun x => x.2 = none) ≤ 2 * ε ∧
      (∀ (j : Fin r) (f : A → ℝ) (_h : ∀ x, 0 ≤ f x),
        R.Ex (fun x => gain j (fun i => f (X x.1 i)) x.2) ≤ q.Ex f) := by
  classical
  have hnp : 0 < n := by omega
  have hNr : (0:ℝ) < n := by exact_mod_cast hnp
  choose c hc using choose_tickets r n hr hnp
  let p (i : Fin n) := P.send fun x => X x i
  let Q (x) := pack (fun i : Fin n => tagChance (p i) q (X x i))
  let S (x : Fin n → Bool) := Finset.univ.filter (fun i => x i = true)
  let k (x : Ω) := (Q x).through fun y => c (S y)
  let R := P.withNext k
  have hTag (x) (f : Fin n → ℝ) :
      (Q x).Ex (fun b => ∑ i ∈ S b, f i) =
        ∑ i : Fin n, (tagChance (p i) q (X x i)).Ex (fun b : Bool => if b then f i else 0) := by
    unfold S Q
    simp_rw [Finset.sum_filter,Ex_finset_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Ex_pack_proj _ i (fun b : Bool => if b then f i else 0)
  have hComp (f : A → ℝ) :
      P.Ex (fun x => (Q x).Ex fun b => ∑ i ∈ S b, f (X x i)) =
        ∑ i : Fin n, ∑ a, min (p i a) (q a) * f a := by
    have HH (x : Ω) := hTag x (fun i => f (X x i))
    simp_rw [HH,Ex_finset_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← tag_test]
    exact (Ex_send P (fun x => X x i) (fun y =>
      (tagChance (p i) q y).Ex (fun b => if b then f y else 0))).symm
  have hTick (x) (j : Fin r) (f : Fin n → ℝ) :
      (k x).Ex (gain j f) =
        (Q x).Ex (fun b => if r ≤ (S b).card then (∑ i ∈ S b, f i)/n else 0) := by
    unfold k; rw [Ex_through]; simp_rw [hc]
  refine ⟨k,?_,?_⟩
  · let j : Fin r := ⟨0,hr⟩
    let F := fun (_ : Fin n) => (1:ℝ)
    have hg : R.prob (fun x => x.2 = none) =
        1 - P.Ex (fun x => (k x).Ex (gain j F)) := by
      unfold prob
      rw [← Ex_withNext P k (fun x => gain j F x.2)]
      calc
        _ = R.Ex fun x => 1-gain j F x.2 := by
          congr 1; funext x; cases x with
          | mk a b => cases b <;> simp [gain,F]
        _ = _ := by rw [Ex_sub (f:=fun _ => 1),Ex_const]
    have h1 (x : Ω) :
        2/n * (Q x).Ex (fun b => ∑ i ∈ S b, F i)-1 ≤ (k x).Ex (gain j F) := by
      rw [hTick]
      have HH (b : Fin n → Bool) :
          2/(n:ℝ) * (∑ i ∈ S b, F i) - 1 ≤ if r ≤ (S b).card then
            (∑ i ∈ S b, F i)/n else 0 := by
        have ha : (↑n:ℝ) = 2*(r:ℝ) := by exact_mod_cast hn
        have hb : ((S b).card:ℝ) ≤ n := by exact_mod_cast
          (by simpa using Finset.card_le_univ (S b) : (S b).card ≤ n)
        simp only [F,Finset.sum_const,nsmul_eq_mul,mul_one]
        split_ifs with H
        · field_simp <;> linarith
        · have : ((S b).card:ℝ) ≤ r := by exact_mod_cast (le_of_not_ge H)
          field_simp <;> linarith
      refine le_trans (b:=(Q x).Ex (fun b => 2/(n:ℝ)*(∑ i ∈ S b, F i)-1))
        ?_ (Ex_mono _ HH)
      rw [Ex_sub,Ex_lmul,Ex_const]
    have HE := hComp (fun _ => 1)
    have HF : (n:ℝ)*(1-ε) ≤ P.Ex fun x => (Q x).Ex (fun b => ∑ i ∈ S b, F i) := by
      unfold F; rw [HE]
      simp_rw [mul_one,tv_common]
      apply le_trans (b:=∑ i : Fin n,(1-ε)) _ (Finset.sum_le_sum _)
      · simp; apply le_of_eq; ring
      intro i _; exact sub_le_sub_left (hε i) _
    have HL := P.Ex_mono h1
    rw [Ex_sub,Ex_lmul,Ex_const] at HL
    change R.prob _ ≤ _
    rw [hg]
    field_simp at HL

    nlinarith
  · intro j f hf
    change R.Ex _ ≤ _
    unfold R; rw [Ex_withNext]
    have h1 (x : Ω) :
        (k x).Ex (gain j (fun i => f (X x i))) ≤
          (Q x).Ex (fun b => ∑ i ∈ S b, f (X x i)) * (n:ℝ)⁻¹ := by
      rw [hTick, ← Ex_mul]
      apply Ex_mono
      intro b
      split_ifs
      · simp [div_eq_mul_inv]
      · exact mul_nonneg (Finset.sum_nonneg (fun i _ => hf _)) (by positivity)
    refine le_trans (Ex_mono P h1) ?_
    rw [Ex_mul,hComp]
    apply le_trans (b := (∑ i : Fin n, q.Ex f) * (n:ℝ)⁻¹)
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (min_le_right _ _) (hf _)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_eq; field_simp

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Thinning
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Thinned coupling -/

open Function Set Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A G Ω I : Type} [Fintype A] [Fintype G] [Fintype Ω] [Fintype I] [DecidableEq I]
    [AddCommGroup G] [DecidableEq G]
set_option linter.unusedSectionVars false

lemma lnS_bound (P : Law Ω) (X : Ω → I → A) (tag : A → G) :
    P.H (fun x => tot tag (X x)) ≤ lnS I tag := by
  classical
  refine entropy_le_log_size _ _ fun x hx => ?_
  obtain ⟨a,rfl,ha⟩ := (send_pos_iff _ _ _).mp hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma lnS_nonneg (I : Type) [Fintype I] [DecidableEq I] (tag : A → G) :
    0 ≤ lnS I tag := by
  unfold lnS
  cases (sums I tag).card with
  | zero => simp
  | succ n => exact log_nonneg (by simp)


lemma kl_le_by_height (d : ℝ) (hd : 0 < d) (P Q : Law A) (h : ∀ x, d*P x ≤ Q x) :
    P.kl Q ≤ -log d := by
  rw [kl_ex,show -log d = P.Ex _ from (Ex_const P (-log d)).symm]
  refine Ex_mono_mem P ?_
  intro x hx
  have H := Real.log_le_log (mul_pos hd hx) (h x)
  rw [log_mul hd.ne' hx.ne'] at H
  linarith

lemma fill_cost (tag : A → G) (c : G → ℝ) (hc : c 0=0) (q : Law A)
    (d : ℝ) (hd : 0 < d) (Q : I → Law A) (hq : ∀ i x, d*Q i x ≤ q x) :
    d * bill tag c q (pack Q) (fun x => x) (fun _ => 0) ≤
      Fintype.card I + d * lnS I tag := by
  have hh (i : I) : (Q i).dominated q :=
    fun x hx => lt_of_lt_of_le (mul_pos hd hx) (hq i x)
  have heq : covered (pack Q) (fun x => x) q :=
    fun x hx i => hh i _ ((pack_pos Q x).mp hx i)
  rw [bill_with_entropy heq,send_id,pack_kl hh]
  have Hk : ∑ i, kl (Q i) q ≤ ∑ _i : I, -log d := Finset.sum_le_sum
    (fun i _ => kl_le_by_height d hd (Q i) q (hq i))
  have Hs := lnS_bound (pack Q) (fun x => x) tag
  unfold ans
  simp only [add_zero]
  have Hn := Hcond_nonneg (pack Q) (fun _ => (0:G)) (fun x => x)
  simp_rw [hc,Ex_const]
  have HC := Real.negMulLog_le_one_sub_self hd.le
  unfold negMulLog at HC
  have hsub : d*(-log d) ≤ 1 := by linarith
  calc
    _ ≤ d*((∑ _i : I, -log d)+lnS I tag) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      linarith
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have H : (0:ℝ)≤ Fintype.card I := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsub H]

private lemma complete_row (δ : ℝ) (hd : 0 ≤ δ) (P : Law A) (a : A → ℝ)
    (_h0 : ∀ x, 0 ≤ a x) (hp : ∀ x, a x ≤ P x) (ht : ∑ x, a x = 1-δ) :
    ∃ R : Law A, ∀ x, a x + δ*R x = P x := by
  have h : ∑ x, (P x - a x) = δ := by rw [Finset.sum_sub_distrib,P.total,ht]; ring
  obtain hz|hz := eq_or_lt_of_le hd
  · refine ⟨P,fun x => ?_⟩
    have HH := Finset.single_le_sum (s:=Finset.univ) (f:=fun x => P x-a x)
      (fun x _ => sub_nonneg.mpr (hp x)) (Finset.mem_univ x)
    rw [← hz,zero_mul]; linarith [hp x]
  · refine ⟨proportional (fun x => P x-a x) (fun x => sub_nonneg.mpr (hp x)) (by rw [h]; exact hz),fun x => ?_⟩
    rw [proportional_apply,h]; field_simp <;> ring

theorem thinned_bill (tag : A → G) (c : G → ℝ) (hc : ∀ x, 0 ≤ c x) (hc0 : c 0 = 0)
    (r n : ℕ) (hr : 0 < r) (hn : n=2*r)
    (P : Law Ω) (X : Ω → Letters n A) (U : Ω → G) (q : Law A)
    (hcov : covered P X q) (ε : ℝ) (hε : ∀ i, tv (P.send (fun x => X x i)) q ≤ ε) :
    ∃ Q : Law (WordSample r A G), (∀ i, Q.send (fun a => a.1 i) = q) ∧
      bill tag c q Q Prod.fst Prod.snd ≤ bill tag c q P X U +
        log (Fintype.card (Ticket r n)) + (r + 2*ε*lnS (Fin r) tag) := by
  classical
  obtain ⟨k, hδ, h⟩ := thin_sampler r n hr hn P q X ε hε
  let R := P.withNext k
  let W := Ticket r n
  let Z : Ω × W → W := Prod.snd
  let D := R.send Prod.snd
  let δ := D none
  have hd : 0 ≤ δ := D.nonneg _
  have hds : δ ≤ 2*ε := le_trans (le_of_eq (send_apply R Prod.snd none)) hδ
  let X' (p : Ω × W) := X p.1
  let U' (p : Ω × W) := U p.1
  let QA (e : Fin r ↪ Fin n) : Law (WordSample r A G) :=
    (R.after Z (some e)).send (fun x => (keep X' e x,U' x))
  let m (i : Fin r) (a : A) :=
    ∑ e : Fin r ↪ Fin n, D (some e) * ((QA e).send (fun x => x.1 i)) a
  have hmm (i : Fin r) (f : A → ℝ) :
      ∑ e : Fin r ↪ Fin n, D (some e)* (QA e).Ex (fun x => f (x.1 i)) =
        R.Ex (fun x => gain i (fun j => f (X' x j)) x.2) := by
    let V (j : W) (x : Ω × W) := gain i (fun a => f (X' x a)) j
    have H : D.Ex (fun w => (R.after Z w).Ex (V w)) = _ :=
      R.after_Ex_sum Z V
    refine Eq.trans ?_ H
    change _ = ∑ w, D w * (R.after Z w).Ex (V w)
    rw [Fintype.sum_option]
    unfold V gain
    change _ = D none*((R.after Z none).Ex fun _ => 0)+(∑ e : Fin r ↪ Fin n,D (some e)*((R.after Z (some e)).Ex fun a => f (X' a (e i))))
    rw [Ex_const,mul_zero,zero_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [QA]
    rw [Ex_send]; rfl
  have Hm0 (i a) : 0 ≤ m i a := Finset.sum_nonneg fun e _ =>
    mul_nonneg (D.nonneg _) ((send _ _).nonneg _)
  have Hmp (i a) : m i a ≤ q a := by
    let f (x : A) : ℝ := if x=a then 1 else 0
    have HH := h i f (by intro x; unfold f; split_ifs <;> norm_num)
    change R.Ex (fun x => gain i (fun j => f (X' x j)) x.2) ≤ _ at HH
    rw [← hmm] at HH
    have H1 (P : Law A) : P.Ex f = P a := by unfold f Ex; simp
    have H2 (e : Fin r ↪ Fin n) :
        (QA e).Ex (fun x => f (x.1 i)) = (QA e).send (fun x => x.1 i) a :=
      (Ex_send (QA e) (fun x => x.1 i) f).symm.trans (H1 _)
    simp_rw [H1,H2] at HH; exact HH
  have ht (i) : ∑ a, m i a = 1-δ := by
    unfold m
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Law.total,mul_one]
    have HH := D.total
    rw [Fintype.sum_option] at HH
    unfold δ; linarith
  choose R' hR using fun i => complete_row δ hd q (m i) (Hm0 i) (Hmp i) (ht i)
  let Ξ : Law (WordSample r A G) := (pack R').send (fun x => (x,0))
  let T (x : Ticket r n) := match x with
    | none => Ξ
    | some e => QA e
  refine ⟨D.through T,fun i => ?_,?_⟩
  · apply Law.ext; intro a
    let f (x : WordSample r A G) := x.1 i
    have heq : (D.through T).send f = D.through (fun w => (T w).send f) := by
      apply ext_of_Ex; intro g; rw [Ex_send]
      simp_rw [Ex_through,Ex_send]
    change (D.through T).send f a = q a
    rw [heq,through_apply,Ex,Fintype.sum_option]
    have h1 : (T none).send f a = R' i a := by
      change (((pack R').send _).send _) _ = _
      unfold f; rw [send_send]
      exact congrArg (fun P : Law A => P a) (marginalPack _ i)
    rw [h1]
    exact (add_comm _ _).trans (hR i a)
  let C (Q : Law (WordSample r A G)) := bill tag c q Q Prod.fst Prod.snd
  let V (w) := bill tag c q (R.after Z w) X' U'
  have HV : D.Ex V ≤ bill tag c q P X U + log (Fintype.card (Ticket r n)) := by
    have heq : bill tag c q R X' U' = bill tag c q P X U :=
      calc
        _ = bill tag c q (R.send Prod.fst) X U := (bill_send tag c q R X U Prod.fst).symm
        _ = _ := by rw [show R.send Prod.fst = P from send_fst_withNext P k]
    refine (bill_condition tag c q R X' U' Z).trans ?_
    rw [heq]
    exact add_le_add_right (H_card _ _) _
  have hr' : covered R X' q := fun x hx i => hcov _ (by
      have H := R.send_pos Prod.fst hx; rwa [show R.send Prod.fst=P from send_fst_withNext P k] at H) i
  have hb (e : Fin r ↪ Fin n) :
      D (some e)*C (QA e) ≤ D (some e)*V (some e) := by
    obtain hh|hh := eq_or_lt_of_le (D.nonneg (some e))
    · rw [← hh,zero_mul,zero_mul]
    · apply mul_le_mul_of_nonneg_left _ hh.le
      unfold C QA
      rw [bill_send]
      exact bill_subfamily tag c q (R.after Z _) X' U' (covered_after hr' Z _ hh) _ e.injective
  have hxy : δ*C Ξ ≤ r + 2*ε*lnS (Fin r) tag + δ*V none := by
    obtain he|he := eq_or_lt_of_le hd
    · rw [← he,zero_mul,zero_mul]
      have := lnS_nonneg (Fin r) tag
      have : 0 ≤ ε := by linarith
      positivity
    unfold C Ξ
    rw [bill_send]
    have hF := fill_cost tag c hc0 q δ he R' (fun i x => by linarith [hR i x,Hm0 i x])
    rw [Fintype.card_fin] at hF
    have hV : 0 ≤ V none := bill_nonneg (covered_after hr' Z _ he) _ _ hc _
    refine hF.trans ?_
    nlinarith [lnS_nonneg (Fin r) tag]
  refine (bill_through_le tag c q D Prod.fst Prod.snd T).trans ?_
  change D.Ex (fun w => C (T w)) ≤ _ + _
  calc
    _ ≤ D.Ex V + (r+2*ε*lnS (Fin r) tag) := by
      unfold Ex
      rw [Fintype.sum_option,Fintype.sum_option]
      dsimp only [T]
      have HH := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hb e)
      unfold δ at hxy
      linarith
    _ ≤ _ := add_le_add_left HV _

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Low
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Initial estimates for contextual costs -/
open Function Filter Set
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A Ω G : Type} [Fintype A] [Fintype Ω] [Fintype G] [AddCommGroup G]
    [DecidableEq G] {n : ℕ}
set_option linter.unusedSectionVars false


lemma initial_pack (p : Law A) (m : ℕ) :
    lblP (initial p) m = (iid p m).send
      (fun x => fun i => (x i,())) := by
  unfold lblP iid initial
  exact (sendPack (fun _ => p) (fun _ (x : A) => (x,()))).symm

lemma G_initial (tag : A → G) (p : Law A) (m : ℕ) :
    fundG tag (initial p) m = (iid p m).H (tot tag) := by
  unfold fundG
  rw [initial_pack]
  exact (Hcond_send (iid p m) (fun x i => (x i,()))
    (lblSum tag (initial p) m) (lblCtx (initial p) m)).trans (Hcond_constant _ _ (fun _ => ()))

lemma K_initial (tag : A → G) (c : G → ℝ) (p : Law A) (m r : ℕ) :
    fundK tag c (initial p) m r = opt r (iid p m) (tot tag)
      (fun _ => fun _ : Fin m => ()) id c := by
  unfold fundK
  rw [initial_pack]
  exact opt_proj (lblSum tag (initial p) m) (lblCtx (initial p) m) id c
    (iid p m) (fun x i => (x i,())) r

lemma I_initial (tag : A → G) (p : Law A) (r : ℕ) :
    fundI tag (initial p) r = opt r p tag (fun _ => ()) (fun _ : Unit => (0:G))
      (fun _ => 0) := by
  unfold fundI initial
  exact opt_proj (fun x : A×Unit => tag x.1) Prod.snd _ _ p (fun x => (x,())) r

lemma trial_initial {E Z : Type} [Fintype E] [Fintype Z] [Nonempty E]
    (tag : A → G) (p : Law A) (e : E → G) (c : E→ℝ) (z : Z)
    (P : Law Ω) (X : Ω → Letters n A) (U : Ω → E)
    (h : hasRows p P X) :
    rent tag (fun _ => z) e c P X U =
      (∑ i, P.Ex (fun a => -log (p (X a i)))) -
        P.Hcond X (ans tag X (fun a => e (U a))) + P.Ex (fun a => c (U a)) := by
  have hz (i : Fin n) :
      P.Hcond (readP X i) ((fun _ => z) ∘ readP X i) =
      P.Ex (fun a => -log (p (X a i))) := by
    have h1 : P.Hcond (readP X i) (fun _ => z) = P.H (readP X i) :=
      Hcond_constant _ _ _
    rw [show (fun (_:A) => z) ∘ readP X i = fun _ => z from rfl,h1,H_log,h i]; rfl
  unfold rent
  simp_rw [hz]
  congr 2
  apply Hcond_right_partition
  simp only [Prod.mk.injEq]; tauto

lemma K_initial_le (tag : A → G) (c : G → ℝ) (p : Law A) (m r : ℕ)
    (P : Law Ω) (X : Ω → Letters r (Letters m A)) (U : Ω → G)
    (h : hasRows (iid p m) P X) :
    fundK tag c (initial p) m r ≤ bill (tot tag) c (iid p m) P X U := by
  rw [K_initial]
  apply le_trans (opt_le_rent _ _ _ _ _ P X U h) (le_of_eq ?_)
  rw [trial_initial _ _ _ _ _ _ X U h]; rfl

lemma exact_zero_g {I : Type} [Fintype I] [DecidableEq I]
    (P : Law Ω) (X : Ω → I → A) (tag : A → G) (q : Law A) (h : covered P X q) :
    bill tag (fun _=>0) q P X (fun _=>0) =
      (P.send X).kl (pack (fun _ => q)) + P.H (fun a => tot tag (X a)) := by
  rw [bill_with_entropy h,Hcond_determined (P:=P) (X:=fun _=>0) (W:=X) (fun _ _ _ => rfl)]
  unfold ans
  simp_rw [add_zero,Ex_const]
  ring

lemma I_initial_le (tag : A → G) (p : Law A) (r : ℕ)
    (P : Law Ω) (X : Ω → Letters r A) (hh : hasRows p P X) :
    fundI tag (initial p) r ≤ (P.send X).kl (iid p r)+P.H (fun a => tot tag (X a)) := by
  rw [I_initial]
  apply le_trans (opt_le_rent _ _ _ _ p P X (fun _ => ()) hh)
  rw [trial_initial _ _ _ _ _ _ X _ hh]
  change bill tag (fun _=>0) p P X (fun _=>0) ≤ _
  exact (exact_zero_g P X tag p (kl_covered P X p hh)).le

/-- Compare the entropy of the exact sum with the entropy of the perturbed sum and the error. -/
lemma sum_entropy {I : Type} [Fintype I] [DecidableEq I]
    (P : Law Ω) (X : Ω → I → A) (U : Ω → G) (tag : A → G)
    (c : G → ℝ) (hc : ∀ x, 0 ≤ c x) (q : Law A) (hcov : covered P X q)
    (Q : Law G) (hQ : ∀ y, 0 < Q y) (L : ℝ) (hL : ∀ y, -log (Q y) = L+c y) :
    let F := bill tag c q P X U
    P.H (fun a => tot tag (X a)) + (P.send X).kl (pack fun _ => q) ≤ 3*F+2*L := by
  intro F
  let S (a) := tot tag (X a)
  let Z := ans tag X U
  have hEnt : P.H U ≤ L + P.Ex (fun a => c (U a)) := by
    have H := entropy_le_cross_aux (P.send U) Q Q.nonneg Q.total.le fun x _ => hQ x
    refine H.trans (le_of_eq ?_)
    unfold crossE
    simp_rw [hL,Ex_send,Ex_add,Ex_const]
  have hBill : P.Ex (fun a => c (U a)) ≤ F :=
    ((le_add_of_nonneg_left (kl_nonneg (covered_pack hcov))).trans
      (kl_le_bill hcov tag c hc _))
  have hH := bill_with_entropy hcov tag c U
  change F = _+(P.H Z-_)+_ at hH
  have HI : P.H S ≤ P.H Z + P.H U := by
    have H1 : P.H S ≤ P.H (fun a => (U a,Z a)) :=
      H_le_of_determined _ fun a b hh => by
        have hi := Prod.mk.inj hh
        change U a=U b ∧ S a+U a=S b+U b at hi
        exact add_right_cancel (b:=U b) (by rw [← hi.2,hi.1])
    have H2 := Hcond_le_H P U Z
    rw [H_pair_chain] at H1; linarith
  have hC := Hcond_le_H P U X
  change P.H S + _ ≤ _
  linarith [P.Ex_nonneg (fun a => hc (U a))]


namespace Starting
variable {tag : A → G} {c : G → ℝ} {N m : ℕ} {E ε : ℝ} (s : Starting tag c N m E ε)

lemma cover : covered s.P Prod.fst s.q := kl_covered _ _ _ s.marg

lemma exact_bound (hc : ∀ x, 0 ≤ c x) (Q : Law G) (hQ : ∀ y, 0 < Q y)
    (L : ℝ) (hL : ∀ y, -log (Q y)=L+c y)
    (n : ℕ) (hn : n ≤ N) :
    let X := prefixB (α:=A) (Ω:=WordSample N A G) Prod.fst n hn
    s.P.H (fun a => tot tag (X a)) + (s.P.send X).kl (iid s.q n) ≤ 3*E+2*L := by
  intro X
  have h1 := bill_subfamily tag c s.q s.P Prod.fst Prod.snd s.cover
    (offset 0 n (show 0+n ≤ N by omega)) (offset_injective _ _ _)
  change bill tag c s.q s.P X Prod.snd ≤ _ at h1
  refine (sum_entropy s.P X Prod.snd tag c hc s.q (covered_subfamily s.cover _) Q hQ L hL).trans ?_
  linarith [s.bound]

lemma I_upper (hc : ∀ x, 0 ≤ c x) (Q : Law G) (hQ : ∀ y, 0 < Q y)
    (L : ℝ) (hL : ∀ y,-log (Q y)=L+c y) (n : ℕ) (hn : n ≤ N) :
    fundI tag (initial s.q) n ≤ 3*E+2*L := by
  have h := s.exact_bound hc Q hQ L hL n hn
  let X := prefixB (α:=A) (Ω:=WordSample N A G) Prod.fst n hn
  have heq : hasRows s.q s.P X := fun i => s.marg (offset 0 n _ i)
  refine (I_initial_le tag s.q n s.P X heq).trans ?_
  rw [add_comm]
  exact h

lemma near_small (n : ℕ) (hn : n ≤ m) :
    tv (s.P.send (prefixB Prod.fst n (hn.trans s.within))) (iid s.q n) ≤ ε := by
  let X : Letters m A → Letters n A := fun x i => x (offset 0 n (by omega : 0+n ≤ m) i)
  have h := tv_data_processing (s.P.send (prefixB Prod.fst m s.within)) (iid s.q m) X
  rw [send_send] at h
  have hh : (iid s.q m).send X = iid s.q n :=
    sendPack_embedding _ _ (offset_injective _ _ _)
  rw [hh] at h
  apply le_trans _ s.near
  have he : (fun a : WordSample N A G => X (prefixB Prod.fst m s.within a)) = prefixB Prod.fst n (hn.trans s.within) := by
    funext x ⟨i,hi⟩; simp only [X,prefixB,readBlock,keep,offset,zero_add]
  rwa [he] at h
lemma G_upper (hc : ∀ x, 0 ≤ c x) (Q : Law G) (hQ : ∀ y, 0 < Q y)
    (L : ℝ) (hL : ∀ y,-log (Q y)=L+c y) (n : ℕ) (hn : n ≤ m) :
    fundG tag (initial s.q) n ≤ 3*E+2*L+log 2 + ε*lnS (Fin n) tag := by
  rw [G_initial]
  let X := prefixB (α:=A) (Ω:= WordSample N A G) Prod.fst n (hn.trans s.within)
  let Y := tot tag (ι:=Fin n)
  have H1 : tv ((iid s.q n).send Y) ((s.P.send X).send Y) ≤ ε := by
    rw [tv_comm]
    exact (tv_data_processing _ _ Y).trans (s.near_small n hn)
  have HT := entropy_le_of_tv ((iid s.q n).send Y) ((s.P.send X).send Y)
    (sums (Fin n) tag) fun x hx => by
      obtain ⟨a,rfl,_⟩ := (send_pos_iff _ _ _).mp hx
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  change _ ≤ (s.P.send X).H Y + (_ + _ * lnS (Fin n) tag) at HT
  have hk : dominated (s.P.send X) (iid s.q n) := covered_pack
    (covered_subfamily s.cover _)
  have he := s.exact_bound hc Q hQ L hL n (hn.trans s.within)
  change s.P.H _+kl (s.P.send X) _ ≤ _ at he
  apply HT.trans
  rw [H_send]
  nlinarith [kl_nonneg hk,lnS_nonneg (Fin n) tag]

lemma block_near (n : ℕ) (hn : n ≤ m) (g : Fin n → Fin N) (hg : Injective g) :
    tv (s.P.send (keep Prod.fst g)) (iid s.q n) ≤ ε := by
  let f := offset 0 n (by have := s.within; omega : 0+n ≤ N)
  have Hf : Injective f := offset_injective _ _ _
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair _ _ Hf hg
  have hh :=
    congrArg (fun R : Law (WordSample N A G) => R.send (keep Prod.fst f)) (s.sym e)
  rw [send_send] at hh
  have heq : (fun x : WordSample N A G => keep Prod.fst f (appPerm e x)) =
      keep Prod.fst g := by
    funext x i; dsimp only [keep,appPerm]; rw [he i]
  rw [heq] at hh
  rw [hh]
  exact s.near_small n hn

lemma block_card (n r : ℕ) :
    lnS (Fin r) (tot tag (ι:=Fin n)) = lnS (Fin (r*n)) tag := by
  let e := finProdFinEquiv (m:=r) (n:=n)
  have hh (x : Fin (r*n) → A) :
      tot tag x = tot (tot tag (ι:=Fin n)) (fun i : Fin r => fun j => x (e (i,j))) := by
    unfold tot
    rw [← Fintype.sum_equiv e (fun i => tag (x (e i))) (fun i => tag (x i)) (fun _ => rfl),
      Fintype.sum_prod_type]
  have H : sums (Fin (r*n)) tag = sums (Fin r) (tot tag (ι:=Fin n)) := by
    ext a
    simp only [sums,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(hh x).symm⟩
    · rintro ⟨x,rfl⟩
      refine ⟨(fun i => x (e.symm i).1 (e.symm i).2),?_⟩
      rw [hh]; simp
  simp only [lnS,H]

lemma K_upper (hc : ∀ x, 0 ≤ c x) (hc0 : c 0 = 0)
    (n r : ℕ) (hr : 0 < r) (hn : n ≤ m) (hn' : 2*r*n ≤ N) :
    fundK tag c (initial s.q) n r ≤ E + log (Fintype.card (Ticket r (2*r))) +
      (r + 2*ε*lnS (Fin (r*n)) tag) := by
  let g : Fin (2*r) × Fin n → Fin N := offset 0 ((2*r)*n) (by omega) ∘ finProdFinEquiv
  have hg : Injective g := (offset_injective _ _ _).comp finProdFinEquiv.injective
  let X (x : WordSample N A G) (i : Fin (2*r)) (j : Fin n) := x.1 (g (i,j))
  let q := iid s.q n
  have Hc : covered s.P X q := by
    intro x hx i; exact (pack_pos _ _).mpr (fun j => s.cover x hx (g (i,j)))
  have Hm (i : Fin (2*r)) : tv (s.P.send (fun x => X x i)) q ≤ ε :=
    s.block_near _ hn (fun j => g (i,j)) (fun _ _ h => congrArg Prod.snd (hg h))
  obtain ⟨Q,hQ,hb⟩ := thinned_bill (tot tag (ι:=Fin n)) c hc hc0 r (2*r) hr rfl
    s.P X Prod.snd q Hc ε Hm
  let X' := keep (Prod.fst : WordSample N A G → _) g
  have heq : bill (tot tag (ι:=Fin n)) c q s.P X Prod.snd =
      bill tag c s.q s.P X' Prod.snd := by
    let Y := ans tag X' Prod.snd
    have hy : ans (tot tag (ι:=Fin n)) X Prod.snd = Y := by
      ext x; unfold Y ans tot
      rw [Fintype.sum_prod_type]; rfl
    unfold bill
    rw [hy, Fintype.sum_prod_type]
    have h2 : s.P.Hcond X Y = s.P.Hcond X' Y := by
      unfold Hcond
      congr 1
      refine H_partition _ fun a b => ?_
      simp only [Prod.mk.injEq,funext_iff,Prod.forall,X,X',keep]
    have h1 (i : Fin (2*r)) : s.P.Ex (fun a => -log (q (X a i))) =
        ∑ j, s.P.Ex (fun a => -log (s.q (X' a (i,j)))) := by
      rw [← Ex_finset_sum]
      apply Ex_congr_mem
      intro x hx
      change -log (∏ j : Fin n, s.q (X x i j)) = _
      rw [log_prod,Finset.sum_neg_distrib]
      · rfl
      · exact fun j _ => (s.cover x hx _).ne'
    rw [h2]
    simp_rw [h1]
    rfl
  have hh := bill_subfamily tag c s.q s.P Prod.fst Prod.snd s.cover g hg
  change bill tag c s.q s.P X' Prod.snd ≤ _ at hh
  rw [heq,block_card] at hb
  refine le_trans (K_initial_le tag c s.q n r Q Prod.fst Prod.snd hQ) ?_
  exact le_trans hb (add_le_add_left (add_le_add_left (hh.trans s.bound) _) _)

end Starting
end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Freeze
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A G V B Ω I : Type} [Fintype A] [Fintype G] [AddCommGroup G]
    [Fintype V] [Fintype Ω] [Fintype B] [Fintype I] [DecidableEq I]
set_option linter.unusedSectionVars false

lemma average_two_below (P : Law Ω) (f g : Ω → ℝ)
    (h0 : ∀ x, 0 < P x → 0 ≤ f x) (h1 : ∀ x, 0 < P x → 0 ≤ g x)
    (F G : ℝ) (hp : 0 < F) (hq : 0 < G) (hf : P.Ex f ≤ F) (hg : P.Ex g ≤ G) :
    ∃ x, 0 < P x ∧ f x ≤ 2*F ∧ g x ≤ 2*G := by
  obtain ⟨x,hx,hh⟩ := P.exists_le_Ex (fun x => F*g x + G*f x)
  rw [Ex_add,Ex_lmul,Ex_lmul] at hh
  have H : F*g x + G*f x ≤ F*G+G*F := le_trans hh (by gcongr)
  exact ⟨x,hx,by nlinarith [h1 _ hx],by nlinarith [h0 _ hx]⟩

/-- A small noisy cost implies a large heat sum (Gibbs comparison). -/
lemma large_heat (P : Law Ω) (q : Law A) (X : Ω → A) (tag : A → G) (U : Ω → G) (c : G → ℝ)
    (hcov : (P.send X).dominated q) (F : ℝ)
    (hF : P.Ex (fun x => -log (q (X x))) - P.Hcond X (fun x => tag (X x)+U x)+
      P.Ex (fun x => c (U x)) ≤ F) :
    ∃ z : G, exp (-F) ≤ q.Ex fun a => exp (-c (z-tag a)) := by
  let Z (a : Ω) := tag (X a)+U a
  let V := P.send Z
  let p z := P.after Z z
  let g (z : G) :=
    (p z).Ex (fun x => -log (q (X x))) - (p z).H X + (p z).Ex (fun x => c (U x))
  have hh : V.Ex g ≤ F := by
    have H (f : Ω → ℝ) :
        V.Ex (fun z => (p z).Ex f) = P.Ex f := after_Ex_sum P Z (fun _ => f)
    unfold g; rw [Ex_add,Ex_sub,H,H]
    change _ - (P.send Z).Ex (fun z => (P.after Z z).H X)+_≤ _
    rw [← Hcond_after]; exact hF
  obtain ⟨z,hz,hze⟩ := V.exists_le_Ex g
  let f a := q a* exp (-c (z-tag a))
  let D := ∑ a, f a
  have hf (a) : 0 ≤ f a := mul_nonneg (q.nonneg _) (exp_nonneg _)
  have hc (a) (ha : 0 < p z a) : 0 < q (X a) := by
    have HH := (after_mem (P:=P) (W:=Z) hz).mp ha
    exact hcov _ (P.send_pos X HH.2)
  have ht : 0 < D := by
    obtain ⟨x,hx⟩ := q.mem_nonempty
    have h : 0 < f x := mul_pos hx (exp_pos _)
    exact lt_of_lt_of_le h (Finset.single_le_sum (s:=Finset.univ) (fun a _ => hf a) (Finset.mem_univ _))
  let Q := proportional f hf ht
  have he (x) (hx : 0 < p z x) :
      -log (Q (X x)) = -log (q (X x))+c (U x)+log D := by
    have hx' := (after_mem (P:=P) (W:=Z) hz).mp hx
    have h : z-tag (X x)=U x := by rw [← hx'.1]; unfold Z; abel
    change -log (f _/D) = _
    rw [log_div (mul_pos (hc _ hx) (exp_pos _)).ne' ht.ne']
    rw [log_mul (hc _ hx).ne' (exp_pos _).ne',h,log_exp]
    ring
  have hd : ((p z).send X).dominated Q := by
    intro a ha
    obtain ⟨y,rfl,hy⟩ := (send_pos_iff _ _ _).mp ha
    exact div_pos (mul_pos (hc y hy) (exp_pos _)) ht
  have HC : (p z).H X ≤ (p z).Ex (fun x => -log (Q (X x))) := by
    rw [← Ex_send (p z) X (fun x => -log (Q x))]
    exact sub_nonneg.mp (kl_nonneg hd)
  have hlin := ((p z).Ex_congr_mem he)
  rw [hlin,Ex_add,Ex_add,Ex_const] at HC
  have h1 : -F ≤ log D := by
    have hi := hze.trans hh
    dsimp only [g] at hi <;> linarith
  refine ⟨z,le_trans (Real.exp_le_exp.mpr h1) (Real.exp_log ht).le⟩

/-- Stack selection with one coordinate per actual letter. -/
lemma stack_select (tag : A → G) (c : G → ℝ) (hc : ∀ x, 0 ≤ c x)
    (p : Law (A×V)) (P : Law Ω) (X : Ω → I → A) (W : Ω → I → V) (U : Ω → G)
    (hp : ∀ i : I, P.send (fun x => (X x i,W x i)) = p)
    (F D : ℝ) (hF : 0 < F) (hD : 0 < D)
    [Nonempty I]
    (hs : Fintype.card I * p.Hcond Prod.fst Prod.snd -
      P.Hcond X (fun x => (ans tag X U x, W x)) + P.Ex (fun x => c (U x)) ≤ F)
    (hd : log (Fintype.card A) - p.Hcond Prod.fst Prod.snd ≤ D) :
    ∃ (q : I → Law A) (z : G),
      exp (-(2*F)) ≤ (pack q).Ex (fun x => exp (-c (z-tot tag x))) ∧
      ∑ i, (log (Fintype.card A)- (q i).entropy) ≤ 2*(Fintype.card I*D) := by
  classical
  let R w := P.after W w
  let k v := (p.after Prod.snd v).send Prod.fst
  let q (w : I → V) (i : I) : Law A := k (w i)
  let Z := ans tag X U
  let Y := P.send W
  have hval (a : Ω) (ha : 0 < P a) (i : I) : 0 < q (W a) i (X a i) := by
    have H0 := P.send_pos (fun a => (X a i,W a i)) ha
    rw [hp i] at H0
    exact (p.after Prod.snd (W a i)).send_pos Prod.fst (p.after_self_pos _ H0)
  have hdom (w : I → V) (hw : 0 < Y w) :
      ((R w).send X).dominated (pack (q w)) := by
    intro x hx
    obtain ⟨a,rfl,ha⟩ := (send_pos_iff _ _ _).mp hx
    have H := (after_mem hw).mp ha
    rw [pack_pos,← H.1]
    exact hval a H.2
  let N := Fintype.card I
  let a (w : I → V) :=
    (R w).Ex (fun x => -log (pack (q w) (X x))) -
      (R w).Hcond X Z + (R w).Ex fun x => c (U x)
  let b (w : I → V) := ∑ i, (log (Fintype.card A) - entropy (q w i))
  have ha (w) (hw : 0 < Y w) : 0 ≤ a w := by
    have hh := kl_nonneg (hdom w hw)
    unfold kl crossE at hh
    rw [Ex_send] at hh
    have ht := Hcond_le_H (R w) X Z
    unfold H at ht
    exact add_nonneg (by linarith) (Ex_nonneg (R w) (fun x => hc _))
  have hb (w : I → V) : 0 ≤ b w :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (entropy_le_log_card _)
  have hrow (i : I) (f : (A×V) → ℝ) :
      P.Ex (fun x => f (X x i,W x i)) = p.Ex f := by
    rw [← Ex_send P (fun x => (X x i,W x i)), hp i]
  have hE : Y.Ex a ≤ F := by
    have hX : Y.Ex (fun w => (R w).Ex fun x => -log (pack (q w) (X x))) =
        ∑ i : I, p.Hcond Prod.fst Prod.snd := by
      let f (w : I → V) (x : Ω) := -log (pack (q w) (X x))
      rw [show Y.Ex _ = P.Ex _ from P.after_Ex_sum W f]
      have H1 (x : Ω) (hx : 0 < P x) :
          f (W x) x = ∑ i, -log (q (W x) i (X x i)) := by
        unfold f; rw [pack_apply,log_prod,Finset.sum_neg_distrib]
        exact fun i _ => (hval x hx i).ne'
      rw [P.Ex_congr_mem H1,Ex_finset_sum,Hcond_log]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hrow i (fun x => -log (k x.2 x.1))
    have HU : Y.Ex (fun w => (R w).Ex (fun x => c (U x))) = _ :=
      P.after_Ex_sum W (fun _ x => c (U x))
    have hz : Y.Ex (fun w => (R w).Hcond X Z) = _ :=
      (Hcond_after_cond P X Z W).symm
    unfold a
    rw [Ex_add,Ex_sub,hX,HU,hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact hs
  have hB : Y.Ex b ≤ N * D := by
    have HH : ∀ i : I, Y.Ex (fun w => entropy (q w i)) = p.Hcond Prod.fst Prod.snd := by
      intro i
      dsimp only [Y]; rw [Ex_send]
      rw [Hcond_after,Ex_send]
      exact hrow i (fun x => entropy (k x.2))
    unfold b
    simp_rw [Ex_finset_sum,Ex_sub,HH,Ex_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  obtain ⟨w,hw,hw',hw''⟩ :=
    average_two_below Y a b ha (fun x _ => hb x) F (N*D) hF
      (mul_pos (by unfold N; positivity) hD) hE hB
  obtain ⟨z,hz⟩ := large_heat (R w) (pack (q w)) X (tot tag) U c (hdom w hw) (2*F) hw'
  exact ⟨q w,z,hz,hw''⟩

lemma freeze (tag : A → G) (hi : Injective tag) (c : G → ℝ) (hc : ∀ x, 0 ≤ c x)
    (P : Labelled A) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (F D : ℝ) (hF : 0 < F) (hD : 0 < D) (hs : fundK tag c P m r ≤ F)
    (hd : log (Fintype.card A) - fundG tag P 1 ≤ D) :
    ∃ (q : (Fin r×Fin m) → Law A) (z : G),
      exp (-(2*F)) ≤ (pack q).Ex (fun x => exp (-c (z-tot tag x))) ∧
      ∑ i, (log (Fintype.card A)- (q i).entropy) ≤ 2*((r:ℝ)*m*D) := by
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  let t := lblSum tag P m
  let C := lblCtx P m
  let Q := lblP P m
  obtain ⟨S,hS,he⟩ := (opt_spec r Q t C (fun x => x) c).1
  let Y := WordSample r (Letters m (A×P.obs)) G
  let X (p : Y) (i : Fin r × Fin m) := (p.1 i.1 i.2).1
  let W (p : Y) (i : Fin r × Fin m) := (p.1 i.1 i.2).2
  have Hrow (i : Fin r×Fin m) : S.send (fun p => (X p i,W p i)) = P.law := by
    have h1 : Q.send (fun x => x i.2) = P.law := marginalPack _ _
    rw [← h1,← hS i.1,send_send]; rfl
  have HQ : Q.Hcond (fun x => x) C = m*P.law.Hcond Prod.fst Prod.snd := by
    have HH := Hcond_vec_pack (fun _ : Fin m => P.law) (fun _ a => a)
      (fun _ => Prod.snd)
    have hi : P.law.Hcond (fun x => x) Prod.snd = P.law.Hcond Prod.fst Prod.snd := by
      unfold Hcond; congr 1; apply H_partition; simp
    simp_rw [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at HH
    exact HH
  let u0 : Y → G := Prod.snd
  let s0 (x : Y) := ans t Prod.fst u0 x
  have ht0 (x : Y) : s0 x = ans tag X u0 x := by
    unfold s0 t lblSum ans tot
    simp only [Fintype.sum_prod_type, Function.comp_apply, X]
  let w0 (x : Y) := ctxt C Prod.fst x
  have h1 : S.Hcond Prod.fst (fun x => (s0 x,w0 x)) =
      S.Hcond X (fun x => (ans tag X u0 x,W x)) := by
    unfold Hcond
    have h' (x y : Y) : w0 x = w0 y ↔ W x=W y := by
      simp only [w0,W,C,ctxt,lblCtx,funext_iff,Prod.forall]
    congr 1
    · apply H_partition
      intro x y
      simp only [Prod.mk.injEq,h',ht0]
      have hy : x.1=y.1 ↔ X x=X y ∧ W x=W y := by
        simp only [X,W,funext_iff,Prod.forall]
        constructor
        · intro h; simp [h]
        · grind
      tauto
    · apply H_partition; simp only [Prod.mk.injEq,h',ht0]; tauto
  have hcost : Fintype.card (Fin r×Fin m)*P.law.Hcond Prod.fst Prod.snd -
      S.Hcond X (fun x => (ans tag X u0 x,W x))+ S.Ex (fun a => c (u0 a)) ≤ F := by
    have HH : rent t C (fun x => x) c S Prod.fst Prod.snd ≤ F := he.le.trans hs
    unfold rent at HH
    rw [rent_first hS,HQ] at HH
    change _ - S.Hcond Prod.fst (fun x => (s0 x,w0 x))+S.Ex (fun x => c (u0 x)) ≤ F at HH
    rw [h1] at HH
    simp only [Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,mul_assoc] at *
    exact HH
  have Hsel := stack_select tag c hc P.law S X W u0 Hrow F D hF hD hcost
    (by rwa [fundG_one tag hi] at hd)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using Hsel
end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Complex
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Complex moments -/
open Function Set Filter
open scoped BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Law
open Real
variable {α β γ I : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype I] [DecidableEq I]

lemma Cx_norm (P : Law α) (f : α → ℂ) : ‖P.Cx f‖ ≤ P.Ex (fun x => ‖f x‖) := by
  unfold Cx
  refine (norm_sum_le _ _).trans ?_
  simp_rw [Ex,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nonneg _)]
  exact le_rfl

lemma norm_Cx_unit (P : Law α) (f : α → ℂ) (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖P.Cx f‖ ≤ 1 := (P.Cx_norm f).trans ((P.Ex_mono h).trans (P.Ex_const 1).le)

lemma Cx_swap (P : Law α) (Q : Law β) (f : α → β → ℂ) :
    P.Cx (fun x => Q.Cx (f x)) = Q.Cx (fun y => P.Cx (fun x => f x y)) := by
  unfold Cx
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma Ex_swap (P : Law α) (Q : Law β) (f : α → β → ℝ) :
    P.Ex (fun x => Q.Ex (f x)) = Q.Ex (fun y => P.Ex (fun x => f x y)) := by
  unfold Ex
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (Q _)]

lemma Cx_prod (P : I → Law α) (f : I → α → ℂ) :
    (pack P).Cx (fun x => ∏ i, f i (x i)) = ∏ i, (P i).Cx (f i) := by
  simp_rw [Cx,pack_apply,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (P i x:ℂ)*f i x)).symm

lemma sq_norm_Cx (P : Law α) (f : α → ℂ) :
    ‖P.Cx f‖^2 = P.Ex (fun x => P.Ex (fun y => (f x*conj (f y)).re)) := by
  have heq : P.Cx f * conj (P.Cx f) =
      P.Cx (fun x => P.Cx (fun y => f x*conj (f y))) := by
    simp_rw [Cx_lmul,Cx_conj,Cx_mul]
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj, heq]
  simp_rw [re_Cx]

lemma Ex_exp (P : Law α) (f : α → ℝ) : exp (P.Ex f) ≤ P.Ex (fun x => exp (f x)) := by
  let C := P.Ex f
  have H (x : ℝ) : exp C * ((x-C)+1) ≤ exp x := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp (x-C)) (exp_nonneg _))
    rw [← exp_add]; simp
  have H' := P.Ex_mono (f:=fun x => exp C*((f x-C)+1)) (g:=fun x => exp (f x))
    (fun x => H (f x))
  rw [Ex_lmul,Ex_add,Ex_sub,Ex_const,Ex_const,show P.Ex f=C from rfl] at H'
  simpa only [sub_self,zero_add,mul_one] using H'

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Phase
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Function Filter
open scoped BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Real Law
variable {A G Θ I Ω : Type} [Fintype A] [Fintype G] [AddCommGroup G]
    [Fintype Θ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option linter.unusedSectionVars false

lemma char_neg (χ : AddChar G ℂ) (hn : ∀ x, ‖χ x‖ = 1) (x : G) :
    χ (-x) = conj (χ x) := by
  apply mul_left_cancel₀ (a := χ x) (by intro h; have H := hn x; rw [h,norm_zero] at H; norm_num at H)
  rw [← χ.map_add_eq_mul,Complex.mul_conj,← Complex.sq_norm, hn]
  simp

lemma char_sum (χ : AddChar G ℂ) (f : I → G) :
    χ (∑ i, f i) = ∏ i, χ (f i) := by
  classical
  suffices H : ∀ s : Finset I, χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) from H _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,χ.map_add_eq_mul,ih]

lemma heat_prod (tag : A→G) (c : G→ℝ) (Q : Law Θ) (χ : Θ→AddChar G ℂ)
    (hn : ∀ t x, ‖χ t x‖=1)
    (hc : ∀ g, ((exp (-c g) : ℝ):ℂ)=Q.Cx (fun t => χ t g))
    (p : I→Law A) (z : G) :
    (pack p).Ex (fun x => exp (-c (z-tot tag x))) ≤
      Q.Ex (fun t => ∏ i, ‖(p i).Cx (fun a => χ t (tag a))‖) := by
  let f (x : I→A) := exp (-c (z-tot tag x))
  have H (x : I→A) (t : Θ) :
      χ t (z-tot tag x) = χ t z * ∏ i, conj (χ t (tag (x i))) := by
    rw [sub_eq_add_neg,(χ t).map_add_eq_mul,char_neg (χ t) (hn t)]
    unfold tot
    rw [char_sum,map_prod]
  let C (i : I) (t : Θ) := (p i).Cx fun a => χ t (tag a)
  have heq :
      (↑((pack p).Ex f) : ℂ) =
        Q.Cx fun t => χ t z * ∏ i, conj (C i t) := by
    rw [← Cx_ofReal]; unfold f
    simp_rw [hc,H]
    rw [Cx_swap]
    apply congrArg

    funext t
    rw [Cx_lmul,Cx_prod p (fun _ x => conj (χ t (tag x)))]
    simp_rw [Cx_conj]; rfl
  have ht := Cx_norm Q (fun t => χ t z * ∏ i, conj (C i t))
  rw [← heq, Complex.norm_real, Real.norm_eq_abs] at ht
  simp_rw [norm_mul,Complex.norm_prod,hn,one_mul,Complex.norm_conj] at ht
  exact le_trans (le_abs_self _) ht

lemma defect_nonneg (tag : A → G) (χ : Θ → AddChar G ℂ) (hn : ∀ t x, ‖χ t x‖=1) (a b t) :
    0 ≤ defect tag χ a b t := by
  unfold defect
  have H := Complex.abs_re_le_norm (χ t (tag a-tag b))
  rw [hn] at H; linarith [(abs_le.mp H).2]

lemma defect_mean (tag : A → G) (χ : Θ → AddChar G ℂ) (hn : ∀ t x, ‖χ t x‖=1)
    (p : Law A) (t) :
    p.Ex (fun a => p.Ex (fun b => defect tag χ a b t)) =
      1- ‖p.Cx (fun a => χ t (tag a))‖^2 := by
  unfold defect
  have h (a b : A) :
      (χ t) (tag a-tag b) = χ t (tag a)*conj (χ t (tag b)) := by
    rw [sub_eq_add_neg,(χ t).map_add_eq_mul,char_neg _ (hn t)]
  simp_rw [h,Ex_sub,Ex_const,sq_norm_Cx]

/-- If the characteristic product has large integral, then it has large volume at the
corresponding defect level. -/
lemma phase_region (Q : Law Θ) (f : I → Θ → ℝ) (hf : ∀ i t, 0 ≤ f i t ∧ f i t ≤ 1)
    {E : ℝ} (he : 1 ≤ E) (h : exp (-(2*E)) ≤ Q.Ex fun t => ∏ i, f i t) :
    let A (x : Θ) := ∑ i, (1-f i x ^ 2)
    exp (-(3*E)) ≤ Q.prob fun x => A x ≤ 8*E := by
  classical
  intro D
  let S (x : Θ) := D x ≤ 8*E
  have h1 (x : ℝ) (hp : 0 ≤ x) : x ≤ exp (-(1-x^2)/2) := by
    have hi := Real.add_one_le_exp (-(1-x^2))
    have hh := Real.exp_pos (-(1-x^2)/2)
    rw [show -(1-x^2)=-(1-x^2)/2+ -(1-x^2)/2 by ring,
      Real.exp_add] at hi
    nlinarith
  have hx (x : Θ) :
      (∏ i, f i x) ≤ (if S x then (1:ℝ) else 0)+ exp (-(4*E)) := by
    split_ifs with H
    · apply le_trans (b:=∏ i : I,(1:ℝ)) (Finset.prod_le_prod (fun i _ => (hf i x).1)
        (fun i _ => (hf i x).2))
      simp [exp_nonneg]
    · apply le_trans (b:=∏ i, exp (-(1-f i x^2)/2)) (Finset.prod_le_prod
        (fun i _ => (hf i x).1) (fun i _ => h1 _ (hf _ _).1))
      have heq : ∑ i, (-(1-f i x^2)/2) = -(D x)/2 := by
        unfold D; rw [← Finset.sum_div,Finset.sum_neg_distrib]
      rw [← Real.exp_sum,heq,zero_add]
      apply exp_monotone; unfold S at H; linarith
  have heq : Q.Ex (fun x => if S x then (1:ℝ) else 0) = Q.prob S := by
    unfold prob
    congr 1
  have H := Q.Ex_mono hx
  rw [Ex_add,heq,Ex_const] at H
  have hb : 2 ≤ exp E := le_trans (by linarith) (Real.add_one_le_exp E)
  have H1 := exp_nonneg (-(4*E))
  have H2 := exp_nonneg (-(3*E))
  have H3 : exp (-(2*E)) = exp (-(3*E))*exp E := by rw [← exp_add]; congr 1; ring
  have H4 : exp (-(3*E)) = exp (-(4*E))*exp E := by rw [← exp_add]; congr 1; ring
  change _ ≤ Q.prob S
  nlinarith


lemma log_gap (P : Law A) [Nonempty A]
    (s : Finset A)
    (hp : (1/2:ℝ) ≤ P.prob fun x => x ∈ s) :
    log (Fintype.card A) - log (s.card:ℝ) ≤
      2*(log (Fintype.card A)-P.entropy+log 2) := by
  classical
  let f (x : A) : Bool := decide (x ∈ s)
  let Q := P.send f
  have h1 : P.entropy = Q.entropy +
      Q.Ex fun b => (P.after f b).entropy := by
    have hI : P.H (fun x => (x,f x)) = P.entropy := by
      rw [← H_self]; apply H_partition; simp
    rw [← hI,H_pair_chain,Hcond_after]
    simp_rw [H_self]
    rfl
  have hh : Q true = P.prob (fun x => x ∈ s) := by
    unfold Q; rw [ send_apply]
    congr; simp [f]
  have hPos : 0 < Q true := by rw [hh]; linarith
  have hcard : 0 < (s.card:ℝ) := by
    obtain ⟨x,hx,_⟩ := (send_pos_iff P f true).mp hPos
    have ht : x ∈ s := by simpa only [f,decide_eq_true_eq] using hx
    exact_mod_cast Finset.card_pos.mpr ⟨x,ht⟩
  let L := log (Fintype.card A)
  let T := log (s.card:ℝ)
  have hT : T ≤ L := Real.log_le_log hcard (by exact_mod_cast Finset.card_le_univ _)
  have H : (P.after f true).entropy ≤ T :=
    entropy_le_log_size _ s fun x hx => by
      simpa only [f,decide_eq_true_eq] using ((after_mem hPos).mp hx).1
  have H' : (P.after f false).entropy ≤ L := entropy_le_log_card _
  have Hb : Q.entropy ≤ log 2 := by simpa using entropy_le_log_card Q
  have HI : Q false + Q true = 1 := by simpa [Fintype.sum_bool,add_comm] using Q.total
  rw [h1,Ex,Fintype.sum_bool]
  change L-T ≤ _
  have : L-T ≤ 2*(L-(Q.entropy+
      (Q true*(P.after f true).entropy + Q false*(P.after f false).entropy))+log 2) := by
    have hPos' := Q.nonneg false
    rw [← hh] at hp
    nlinarith [mul_le_mul_of_nonneg_left H hPos.le,
      mul_le_mul_of_nonneg_left H' hPos', show Q false * L+ Q true * L=L by rw [← add_mul,HI,one_mul]]
  exact this


lemma prob_half (P : Law Ω) (f : Ω → ℝ) (hn : ∀ x, 0 ≤ f x) (E : ℝ) (he : 0 < E)
    (hp : P.Ex f ≤ E) :
    (1/2:ℝ) ≤ P.prob fun x => f x ≤ 2*E := by
  classical
  let p (x : Ω) := f x ≤ 2*E
  let F (x : Ω) := if ¬p x then 1 else (0:ℝ)
  have hh : P.Ex F = P.prob (fun x => ¬p x) := by
    apply congrArg (P.Ex)
    funext x; unfold F
    split_ifs <;> simp_all
  rw [prob_compl] at hh
  have hi (x : Ω) : 2*E * F x ≤ f x := by
    unfold F p; split_ifs with H
    · simp [hn x]
    · simp <;> linarith
  have H := (P.Ex_mono hi).trans hp
  rw [Ex_lmul, hh] at H
  change _ ≤ P.prob p
  nlinarith

lemma alignment (tag : A → G) (c : G → ℝ) (Q : Law Θ) (χ : Θ → AddChar G ℂ)
    (hn : ∀ t x, ‖χ t x‖=1)
    (hc : ∀ g, ((exp (-c g) : ℝ):ℂ)=Q.Cx (fun t => χ t g))
    (p : I → Law A) [Nonempty I] [Nonempty A] (z : G)
    (F D L : ℝ) (he : 1 ≤ F) (hd : 0 < D) (hL : 0 ≤ L)
    (hL' : L ≤ Fintype.card I)
    (hz : exp (-(2*F)) ≤ (pack p).Ex (fun x => exp (-c (z-tot tag x))))
    (hs : ∑ i, (log (Fintype.card A)-entropy (p i)) ≤ 2*(Fintype.card I*D)) :
    ∃ (a : A) (s : Finset A), s.Nonempty ∧
      log (Fintype.card A) - log (s.card:ℝ) ≤ 8*D+2 ∧
      small_defects tag χ Q L s a (35*F) := by
  classical
  let f i (t : Θ) := ‖(p i).Cx (fun a => χ t (tag a))‖
  have hf1 (i : I) (t : Θ) : f i t ≤ 1 := norm_Cx_unit _ _ fun x => (hn _ _).le
  have hf0 (i : I) (t : Θ) : 0 ≤ f i t := norm_nonneg _
  let W (x : Θ) : Prop := ∑ i, (1 - f i x ^ 2) ≤ 8*F
  have hh : exp (-(3*F)) ≤ Q.prob W := phase_region Q f (fun i t => ⟨hf0 _ _,hf1 _ _⟩)
    he (hz.trans (heat_prod _ _ _ _ hn hc p z))
  let P := Q.condP W
  have hW : 0 < Q.prob W := lt_of_lt_of_le (exp_pos _) hh
  let g (i : I) := P.Ex fun t => 1-f i t^2
  let A' (i : I) := log (Fintype.card A)-entropy (p i)
  have hgp (i : I) : 0 ≤ g i := Ex_nonneg P fun t => by
    nlinarith [hf1 i t,hf0 i t]
  let T := (Fintype.card I:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have hg : (uniform I).Ex g ≤ 8*F/T := by
    have hi : ∑ i, g i ≤ 8*F := by
      unfold g
      rw [← Ex_finset_sum]
      refine le_trans (b:=P.Ex fun _ => 8*F) (P.Ex_mono_mem fun x hx => ?_) (P.Ex_const _).le
      exact ((Law.condP_mem hW).mp hx).1
    simp_rw [Ex,uniform_apply,← Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left hi (inv_pos.mpr ht).le)
      (by dsimp [T]; rw [← div_eq_inv_mul])
  have ha : (uniform I).Ex A' ≤ 2*D := by
    simp_rw [Ex,uniform_apply,← Finset.mul_sum,← div_eq_inv_mul]
    exact (div_le_iff₀ ht).mpr (by dsimp only [T,A'] <;> linarith)
  obtain ⟨i, _,hi,hi'⟩ := average_two_below (uniform I) g A' (fun i _ => hgp i)
    (fun i _ => sub_nonneg.mpr (entropy_le_log_card _)) (8*F/T) (2*D)
    (by have := lt_of_lt_of_le zero_lt_one he; positivity) (by positivity) hg ha
  let R := p i
  let G (x y : A) := P.Ex (defect tag χ x y)
  have HG : R.Ex (fun y => R.Ex fun x => G x y) ≤ 16*F/T := by
    have Heq : R.Ex (fun y => R.Ex fun x => G x y) = g i := by
      rw [Ex_swap]
      unfold G
      simp_rw [Ex_swap R P]
      unfold g f
      simp_rw [defect_mean _ _ hn]
      rfl
    rw [Heq]
    exact hi.trans (le_of_eq (by ring))
  obtain ⟨a,ha',ha''⟩ := R.exists_le_Ex (fun y => R.Ex fun x => G x y)
  let s := Finset.univ.filter fun x => G x a ≤ 2*(16*F/T)
  have ha0 : R.Ex (fun x => G x a) ≤ 16*F/T := ha''.trans HG
  have hp : (1/2:ℝ) ≤ R.prob fun x => x ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact prob_half _ _ (fun x => Ex_nonneg _ (fun y => defect_nonneg _ _ hn x a y))
      _ (by have := lt_of_lt_of_le zero_lt_one he; positivity) ha0
  obtain ⟨x,hx,_⟩ := (prob_pos_iff R (fun x => x∈s)).mp
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hp)
  refine ⟨a,s,⟨x,hx⟩,(log_gap R s hp).trans ?_,?_⟩
  · change log (Fintype.card A) - entropy R ≤ _ at hi'
    have hi := Real.log_le_sub_one_of_pos (x:=2) (by norm_num)
    linarith
  intro V hv
  let v (t : Θ) := V.Ex fun x => defect tag χ x a t
  have hB : P.Ex v ≤ 32*F/T := by
    unfold v; rw [Ex_swap P V]
    refine le_trans (b:=V.Ex fun _ => 32*F/T) (V.Ex_mono_mem fun x hx => ?_)
      (V.Ex_const _).le
    have H := (Finset.mem_filter.mp (hv x hx)).2
    change G x a ≤ _
    exact H.trans (le_of_eq (by ring))
  have H1 : P.Ex (fun t => exp ((-L)* v t)) ≥ exp (-(32*F)) := by
    have H := Ex_exp P (fun t => (-L)*v t)
    rw [Ex_lmul] at H
    apply le_trans _ H
    apply exp_monotone
    have hbp := (le_div_iff₀ ht).mp hB
    change L ≤ T at hL'
    have hg1 : 0 ≤ P.Ex v :=
      P.Ex_nonneg fun t => V.Ex_nonneg fun x => defect_nonneg tag χ hn x a t
    nlinarith
  calc
    exp (-(35*F)) = exp (-(3*F))*exp (-(32*F)) := by rw [← exp_add]; congr 1; ring
    _ ≤ Q.prob W * P.Ex (fun t => exp ((-L)*v t)) :=
      mul_le_mul hh H1 (exp_nonneg _) hW.le
    _ ≤ _ := by
      dsimp only [P]
      rw [prob_mul_Ex_condP]
      apply Q.Ex_mono; intro t; split_ifs <;> first | exact le_rfl | exact exp_nonneg _

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Theorem
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Filter Set
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A G Θ : Type} [Fintype A] [Fintype G] [DecidableEq G]
    [AddCommGroup G] [Nonempty A] [Fintype Θ]

omit [Nonempty A] in
lemma init_gap (tag : A → G) (hi : Injective tag) (P : Law A) :
    fundG tag (initial P) 1 = P.entropy := by
  rw [G_initial]
  let Q := iid P 1
  have h : Q.send (fun x => x 0) = P := marginalPack (fun _ => P) _
  change Q.H _ = _; rw [← h]
  refine H_partition Q (X:=tot tag) (Y:=fun x => x 0) (fun _ _ => ?_)
  simp only [tot,Fin.sum_univ_one,hi.eq_iff]

/-- Finite compression from schedule and numerical constraints, before a
choice of scales in terms of height. -/
lemma compress_arrays (tag : A → G) (hi : Injective tag) (q : Law G)
    (hq : ∀ x, 0 < q x) (c : G → ℝ) (hc : ∀ x, 0 ≤ c x) (hc0 : c 0=0)
    (Q : Law Θ) (χ : Θ → AddChar G ℂ) (hn : ∀ t x, ‖χ t x‖=1)
    (hrq : ∀ g, (↑(exp (-c g)):ℂ)=Q.Cx fun t => χ t g)
    (hlog : ∀ g, -log (q g) = -log (q 0) + c g)
    (F L C : ℝ) (hF : 1 ≤ F) (hL : 0 ≤ L)
    (T N m : ℕ) (hm : 0 < m) (hN : m ≤ N) (hT : 3*N ≤ T) (S : Schedule)
    (l u r : ℕ → ℕ)
    (hl : ∀ i, i < S.size → l i ≤ u i ∧ u i ≤ m ∧ 0 < u i ∧ 0 < r i ∧
      2*r i*l i ≤ N ∧ L ≤ (r i:ℝ)*(u i:ℝ))
    (hp : ∀ i j, i < j → j < S.size → u j ≤ l i ∧ r i ≤ r j)
    (hg : ∀ P : Law A, exp (-F) ≤ heatMoment (Fin T) P tag c)
    (hC : 10*F+2*(-log (q 0))+1 ≤ C)
    (hh : ∀ i, i < S.size → 0 < l i)
    (hs : ∀ i, i < S.size →
      2*m*√F/N*lnS (Fin (u i)) tag ≤ F ∧
      log (Fintype.card (Ticket (r i) (2*r i))) + r i +
        2*(2*m*√F/N)*lnS (Fin (r i*l i)) tag ≤ 6*F) :
    ∃ (a : A) (s : Finset A), s.Nonempty ∧
      log (Fintype.card A)-log (s.card:ℝ) ≤
        8*(3*(F/N)+S.loss*C*C/F)+2 ∧ small_defects tag χ Q L s a (350*F) := by
  have hFp : 0 < F := by linarith
  have hCp : 0 < C := by
    have hh := Real.log_nonpos (q.nonneg 0) (q.le_one 0)
    linarith
  have hNp : (0:ℝ)< N := by
    exact_mod_cast (Nat.lt_of_lt_of_le hm hN)
  obtain ⟨p,R,h1,h2,h3,h4,h5⟩ := select_context tag c hc T N m hm hN hT F hFp hg
  let ε := 2*m*√F/N
  let x : Starting tag c N m (3*F) ε := ⟨p,R,h1,h2,h4,hN,h5⟩
  let W := initial p
  have ha (i) (hh : i < S.size) : fundG tag W (u i) ≤ C := by
    have H := x.G_upper hc q hq (-log (q 0)) hlog _ (hl i hh).2.1
    apply H.trans
    unfold ε
    have hj := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith [(hs i hh).1]
  have hb (i) (hh : i < S.size) (hle : 1 ≤ l i) : fundI tag W (r i) ≤ C := by
    refine (x.I_upper hc q hq (-log (q 0)) hlog _ ?_).trans ?_
    · have := (hl i hh).2.2.2.2.1
      nlinarith
    linarith

  obtain ⟨P,hv,hW,i,hi',hK⟩ :=
    reach tag hi c hc W C F hCp hFp S m l u r hm (fun i h => ⟨(hl i h).1,(hl i h).2.1⟩)
      hp ha (fun i h => hb i h (hh i h))
  obtain ⟨hi1,hi2,hu',hr',hn',hL'⟩ := hl i hi'
  have HK : fundK tag c P (u i) (r i) ≤ 10*F := by
    have H := x.K_upper hc hc0 (l i) (r i) hr' (le_trans hi1 hi2) hn'
    have HH := K_anti tag c hv (l i) (r i)
    change fundK tag c W _ _ ≤ _ at H
    dsimp only [ε] at H
    linarith [(hs i hi').2]
  let D := 3*(F/N)+S.loss*C*C/F
  have hD : 0 < D := by unfold D; have := S.loss_pos; positivity
  have Hd : log (Fintype.card A) - fundG tag P 1 ≤ D := by
    rw [show fundG tag W 1 = _ from init_gap tag hi p] at hW
    linarith
  obtain ⟨p',z,hz,hz'⟩ := freeze tag hi c hc P (u i) (r i) hu' hr' (10*F) D
    (by positivity) hD HK Hd
  have : NeZero (r i) := ⟨hr'.ne'⟩
  have : NeZero (u i) := ⟨hu'.ne'⟩
  have H0 := alignment tag c Q χ hn hrq p' z (10*F) D L (by linarith) hD hL
    (by simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]) hz (by
      simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul])
  rwa [show 350*F = 35*(10*F) by ring]
end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Endpoint
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The compression lemma, asymptotic scales -/
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Real Law Params

lemma log_ticket (r j : ℕ) (hr : 1 ≤ r) (h : r ≤ 2^j) (hj : 1 ≤ j) :
    log (Fintype.card (Ticket r (2*r)) : ℝ) ≤ 1 + r*(2*(j:ℝ)) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hcard : Fintype.card (Fin r ↪ Fin (2*r)) ≤ (2*r)^r := by
    have hi := Fintype.card_le_of_injective
      (fun (e : Fin r ↪ Fin (2*r)) => (e : Fin r → Fin (2*r))) (by intro a b hab; ext i : 1; exact congrFun hab i)
    simpa using hi
  have hl2 := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hx : log (2*(r:ℝ)) ≤ 2*(j:ℝ) := by
    rw [log_mul (by norm_num) hp.ne']
    have h1 := Real.log_le_log hp (show (r:ℝ) ≤ 2^j by exact_mod_cast h)
    rw [log_pow] at h1
    have hJ : (1:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  unfold Ticket
  rw [Fintype.card_option]
  have ht : 0 < ((Fintype.card (Fin r ↪ Fin (2*r)) + 1:ℕ):ℝ) := by positivity
  apply le_trans (Real.log_le_log ht (y:=2*(2*(r:ℝ))^r) ?_) ?_
  · have h1 : Fintype.card (Fin r ↪ Fin (2*r)) + 1 ≤ 2*(2*r)^r := by
      have hp : 0 < (2*r)^r := pow_pos (by omega) _
      omega
    exact_mod_cast h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  nlinarith

private lemma approx_error {d h F D T m j : ℝ} (hh : 1 ≤ h) (hj : h ≤ j)
    (hd : 0 < d) (hm : 0 < m) (hD : 1 ≤ D)
    (hF : d/h^2 ≤ F) (hFd : F ≤ D*d)
    (Ht : d=4*T*h^6)
    (H : 1024*D*j^16 ≤ m) (H' : m^4 ≤ d) :
    (2*m*√F/T)*(d*j^2) ≤ F := by
  have hh' : 0 < h := by linarith
  have hF' : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hp : 0 < T := pos_of_mul_pos_left (show 0 < T*(4*h^6) by
    calc 0 < d := hd
         _ = T*(4*h^6) := by rw [Ht]; ring) (by positivity)
  have hw : 8*D*(j^2*h^8) ≤ m := by
    apply le_trans _ H
    have hj1 : 1 ≤ j := hh.trans hj
    calc
      _ ≤ 8*D*(j^2*j^8) := by gcongr
      _ ≤ 1024*D*j^16 := by
        have HH : j^10 ≤ j^16 := pow_le_pow_right₀ hj1 (by omega)
        rw [← pow_add]; gcongr; norm_num
  have hsr : √F ≤ D*√d := by
    have Hx := sq_sqrt hF'.le
    have Hy := sq_sqrt hd.le
    have Hh : D*d ≤ (D*√d)^2 := by
      rw [mul_pow,Hy]; gcongr; nlinarith
    nlinarith [hFd.trans Hh,sqrt_nonneg F, show 0 ≤ D*√d by positivity]
  have hQ : m^2 ≤ √d := by
    have Ht := sq_sqrt hd.le
    nlinarith [show m^4=(m^2)^2 by ring,sqrt_nonneg d,sq_nonneg (m^2-√d)]
  have hz : 8*m*√F*j^2*h^8 ≤ d := by
    calc
      _ ≤ m * √d * (8*D*(j^2*h^8)) := by
        calc
          _ ≤ 8*m*(D*√d)*j^2*h^8 := by gcongr
          _ = _ := by ring
      _ ≤ m*√d*m := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = m^2*√d := by ring
      _ ≤ √d*√d := mul_le_mul_of_nonneg_right hQ (sqrt_nonneg _)
      _ = d := by rw [← sq,sq_sqrt hd.le]
  apply le_trans (b:=d/h^2) _ hF
  apply (le_div_iff₀ (pow_pos hh' 2)).mpr

  have hle : 2*m*√F*j^2*h^2 ≤ T := by
    rw [Ht] at hz
    refine le_of_mul_le_mul_right ?_ (show 0 < 4*h^6 by positivity)
    calc
      _ = 8*m*√F*j^2*h^8 := by ring
      _ ≤ 4*T*h^6 := hz
      _ = T*(4*h^6) := by ring
  calc
    _ = (2*m*√F*j^2*h^2)/T*d := by ring
    _ ≤ 1*d := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr hle) hd.le
    _ = d := one_mul d

private lemma size_bound {d h F D T a : ℝ} (hh : 1 ≤ h) (hd : 0 < d) (hT : 0 < T)
    (hD : 1 ≤ D) (hp : 0 < F) (hF : F ≤ D*d)
    (Ht : d=4*T*h^6)
    (H : D*h^8 ≤ d) (ha : a ≤ 66/h^2) :
    8*(3*(F/T)+a*(20*D*d)*(20*D*d)/F)+2 ≤ 300000*D^2*d^2/(F*h^2) := by
  have hh' : 0 < h := by linarith
  have hc : 0 < 20*D*d := by positivity
  apply (le_div_iff₀ (by positivity : 0 < F*h^2)).mpr
  let x := D^2*d^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hF1 : F^2 ≤ x := by unfold x; rw [← mul_pow]; gcongr
  have hT1 : h^2 ≤ 4*T := by
    have H1 : h^8 ≤ d := le_trans (le_mul_of_one_le_left (by positivity) hD) H
    rw [Ht,show h^8=h^2*h^6 by ring] at H1
    exact le_of_mul_le_mul_right H1 (by positivity)
  have he1 : F/T*(F*h^2) ≤ 4*x := calc
    _ ≤ F/T*(F*(4*T)) := by gcongr
    _ = 4*F^2 := by field_simp
    _ ≤ 4*x := by gcongr
  have he2 : a*(20*D*d)*(20*D*d)/F*(F*h^2) ≤ (66*400)*x := by
    calc
      _ ≤ (66/h^2)*(20*D*d)*(20*D*d)/F*(F*h^2) := by gcongr
      _ = _ := by unfold x; field_simp <;> ring
  have HH : h^2 ≤ h^8 := pow_le_pow_right₀ hh (by norm_num)
  have he3 : F*h^2 ≤ x := by
    have h1 : h^8 ≤ d := le_trans (le_mul_of_one_le_left (by positivity) hD) H
    calc
      _ ≤ (D*d)*(D*d) := by gcongr; nlinarith
      _ = _ := by unfold x; ring
  calc
    _ = 24*(F/T*(F*h^2))+8*(a*(20*D*d)*(20*D*d)/F*(F*h^2))+2*(F*h^2) := by ring
    _ ≤ 300000*x := by linarith
    _ = _ := by unfold x; ring

/-- Compression at the scales in terms of d=2^j. -/
theorem entropy_compression_oai (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ (A G Θ : Type)
      (_ : Fintype A) (_ : Fintype G) (_ : Fintype Θ) (_ : Nonempty A)
      (_ : DecidableEq G) (_ : AddCommGroup G)
      (tag : A → G), Injective tag → ∀ (q : Law G), (∀ x, 0 < q x) →
      ∀ (c : G → ℝ), (∀ x, 0 ≤ c x) → c 0=0 →
      ∀ (Q : Law Θ) (χ : Θ → AddChar G ℂ),
        (∀ t x, ‖χ t x‖=1) →
        (∀ g, (↑(exp (-c g)):ℂ)=Q.Cx (fun t => χ t g)) →
        (∀ g, -log (q g) = -log (q 0) + c g) →
        -log (q 0) ≤ D*height j →
        (∀ n : ℕ, n ≤ 2^(2*j) → lnS (Fin n) tag ≤ height j * j^2) →
        ∀ F : ℝ, height j/(slow j:ℝ)^2 ≤ F → F ≤ D*height j →
        (∀ p : Law A, exp (-F) ≤ heatMoment (Fin (sLen j)) p tag c) →
        ∃ (a : A) (s : Finset A), s.Nonempty ∧
          log (Fintype.card A)-log (s.card:ℝ) ≤
            300000*D^2*(height j)^2/(F*(slow j:ℝ)^2) ∧
          small_defects tag χ Q (long j) s a (350*F) := by
  filter_upwards [array_spec,big_t_real,below_base 16 (1024*D),
    slow_le_j,slow_tendsto.eventually (eventually_ge_atTop 4),t_expr] with j hs ht hb hj h4 hjt
  intro A G Θ _ _ _ _ _ _ tag hi q hq c hc hc0 Q χ hn hrq hlog hq0 hv F hF hFd h
  let d := height j; let t : ℝ := slow j
  have h4' : 4 ≤ t := by unfold t; exact_mod_cast h4
  have htj : t ≤ j := by unfold t; exact_mod_cast hj
  have hd : 0 < d := by unfold d height; positivity
  let N := sSeg j
  have hpN : (0:ℝ) < N := by
    unfold N; exact_mod_cast pow_pos_nat (j-6*ell j-2)
  obtain ⟨hT,hsm,hmd,hil,horder⟩ := hs
  change d=4*N*t^6 ∧ _ at ht
  have hb' : (base j:ℝ) ≤ cap j := by exact_mod_cast base_le_cap j
  have hj1 : (1:ℝ) ≤ (j:ℝ) := by linarith
  have hh : D*t^8 ≤ d := by
    have h1 : (cap j:ℝ) ≤ d := by unfold d height; exact_mod_cast hmd
    calc
      _ ≤ 1024*D*(j:ℝ)^16 := by
        have hx : t^8 ≤ (j:ℝ)^16 := le_trans (pow_le_pow_left₀ (by linarith) htj _) (pow_le_pow_right₀ hj1 (by norm_num))
        gcongr; nlinarith
      _ ≤ _ := hb.trans (hb'.trans h1)
  have h44 : t^2 ≤ d := by
    calc
      t^2 ≤ t^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := le_trans (le_mul_of_one_le_left (by positivity) hD) hh
  have htp : 0 < t := by linarith
  have he : 1 ≤ F := le_trans (b := d / t^2) ((le_div_iff₀ (sq_pos_of_pos htp)).mpr (by simpa)) hF
  let S := searchSched j h4
  obtain ⟨a,s,h1,h2,h3⟩ := compress_arrays tag hi q hq c hc hc0 Q χ hn hrq hlog
    F (long j) (20*D*d) he (by unfold long; positivity)
    (sLen j) N (cap j) (pow_pos_nat _) hsm hT S (stepLow j) (stepHigh j) (stepRows j)
    (by
      intro i _
      have hh := hil i
      exact ⟨hh.1,hh.2.1,pow_pos_nat _,pow_pos_nat _,hh.2.2.1.le,hh.2.2.2.1⟩)
    (by intro i k hik hk; exact horder i k hik hk) h (by dsimp only [d] at * <;> linarith)
    (fun i _ => pow_pos_nat _) (by
      have hn' : N ≤ 2^j := by unfold N sSeg; apply Nat.pow_le_pow_right <;> omega
      have hErr := approx_error (by linarith : (1:ℝ) ≤ t) htj hd
        (show (0:ℝ) < cap j by exact_mod_cast pow_pos_nat (capE j))
        hD hF hFd ht.1 (hb.trans hb') ht.2
      intro i _
      let l := stepLow j i; let r := stepRows j i
      have hlo := hil i
      have hjt : 2^j ≤ 2^(2*j) := Nat.pow_le_pow_right (by omega) (by omega)
      let ε := 2*(cap j:ℝ)*√F/N
      have hε : 0 ≤ ε := by unfold ε; positivity
      have hz (k : ℕ) (hh : k ≤ 2^j) : ε * lnS (Fin k) tag ≤ F :=
        (mul_le_mul_of_nonneg_left (hv k (hh.trans hjt)) hε).trans hErr
      have hp : 0 < r := pow_pos_nat _
      have hl : 0 < l := pow_pos_nat _
      have hqr : 2*r*l=N := hlo.2.2.1
      have hiN : r*l ≤ N := by nlinarith
      have hiR : r ≤ N := le_trans (Nat.le_mul_of_pos_right r hl) hiN
      have HR := hz (r*l) (hiN.trans hn')
      refine ⟨hz _ (hlo.2.1.trans hmd),?_⟩
      have H1 := log_ticket r j hp (hiR.trans hn') (by omega)
      have hb'' : (base j:ℝ) ≤ l := by exact_mod_cast hlo.2.2.2.2
      have hlB : 4*(j:ℝ)*t^2 ≤ l := by
        apply le_trans _ (hb.trans hb'')
        calc
          _ ≤ 4*((j:ℝ)*(j:ℝ)^2) := by rw [mul_assoc]; gcongr
          _ ≤ _ := by
            rw [show (j:ℝ)*(j:ℝ)^2=(j:ℝ)^3 by ring]
            have HH : (j:ℝ)^3 ≤ (j:ℝ)^16 := pow_le_pow_right₀ hj1 (by norm_num)
            gcongr; linarith
      have hND : (N:ℝ) ≤ d := by unfold d height; exact_mod_cast hn'
      have hRN : (r:ℝ)*l ≤ N := by exact_mod_cast hiN
      have hrD : (r:ℝ)*(4*(j:ℝ)) ≤ F := by
        apply le_trans _ hF
        apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlB (by positivity)).trans (hRN.trans hND)
      change log _+(r:ℝ)+ 2 * ε*lnS (Fin (r*l)) tag ≤ _
      nlinarith [show (0:ℝ) ≤ r by positivity])
  exact ⟨a,s,h1,h2.trans
    (size_bound (by linarith : (1:ℝ) ≤ t) hd hpN hD (by linarith) hFd ht.1 hh (searchSched_loss _ h4)),h3⟩
end FourierLLogL.Compress

end OAI
end
end

theorem solution : type_of% @OAI.FourierLLogL.Compress.entropy_compression_oai := @OAI.FourierLLogL.Compress.entropy_compression_oai
