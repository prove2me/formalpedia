-- Prove2me | Definitions.hex_79.hex_1e.Def_SBM_DYN_LibA
-- name    : SBM_DYN_LibA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T04:31:54.096854+00:00
-- url     : https://prove2.me/theorems/791e32f0-6722-5d15-91df-ee517b51a26c
-- title:
--   Seed-space toolkit for stationary matching (part 1)
-- statement:
--   Seed-space toolkit for the stationary dynamic matching model of `DynStochMatching.Reward` (part 1 of 2).
--
--   All arrivals, types, lifetimes and private coins of the model are functions of one i.i.d. $\mathrm{Exp}(1)$ seed array $\omega=(\omega_{k,b})_{k,b\in\mathbb N}$. For an arbitrary instance with $n$ types, this file collects:
--
--   1. Finite-state facts about the model's rate-balance relaxation and its Bellman equation (existence of a bounded Lipschitz relative value function $V$ with gain $g$), used by the source's optimality argument.
--   2. Resampling a single seed coordinate preserves the seed law; the resulting factorization of expectations, the memoryless hazard identity
--   $$\mathbb E\big[F(A+\omega_{s}/r)\big]=r\int \mathbb E\big[\mathbf 1\{A<t<A+\omega_s/r\}F(t)\big]\,dt$$
--   for functionals not depending on $\omega_s$, and the law of the marks (type probabilities $\lambda_i/\sum_l\lambda_l$, coins uniform on $[0,1]$).
--   3. Arrival times, types and departure times as measurable functions of the seeds, and the set of *regular paths* (positive seeds, strictly increasing unbounded arrival times, pairwise distinct event times), which has probability one.
--   4. Bookkeeping of the matching actions taken at one event time (the counts before and after the action, and the reward of the action).
--
--   This is reusable infrastructure for generator (Dynkin) arguments about policies in the seed-space model.
--
--   **Formalization Note** The code is the general part of the verified Prove2Me solution of the `DynStochMatching.Reward` mission (Apache-2.0), split into two files; namespace `DynCore`.
-- source:
--   Aouad–Saritaç, Dynamic stochastic matching under limited time (DynStochMatching.Reward mission, verified Prove2Me solution, Apache-2.0); used for AmaniHamedani–Aouad–Pollner–Saberi arXiv:2411.08218v1, Section 2.3 (pp. 7–8)

import Mathlib
import Definitions.hex_ee.hex_5b.Def_DynStochMatching_Reward_Algorithm
import Definitions.hex_ba.hex_8f.Def_DynStochMatching_Reward_Compatibility
import Definitions.hex_4a.hex_c5.Def_DynStochMatching_Reward_Counts
section
namespace DynStochMatching.Reward
namespace LP
open Matrix MatousekLP.BFS
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.all false
noncomputable section
variable {n : ℕ} (D : Instance n)
abbrev V (n : ℕ) := Fin (n*n+(n+n*n)) → ℝ
def proj (v : V n) : Flow n :=
  ⟨fun i j => v (columnEquiv n (.inl (i,j))),fun i => v (columnEquiv n (.inr (.inl i))),fun _ => 0⟩
def slack (v : V n) (i j : Fin n) : ℝ := v (columnEquiv n (.inr (.inr (i,j))))
lemma dot_expand (f v : V n) :
    f ⬝ᵥ v = (∑ i, ∑ j, f (columnEquiv n (.inl (i,j))) * (proj v).edge i j) +
    ((∑ i, f (columnEquiv n (.inr (.inl i))) * (proj v).abandon i) +
      ∑ i, ∑ j, f (columnEquiv n (.inr (.inr (i,j)))) * slack v i j) := by
  rw [dotProduct,← Equiv.sum_comp (columnEquiv n)]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,proj,slack]
lemma dot_obj (v : V n) :
    (rbProgram D).objective ⬝ᵥ v = flowReward D (proj v) := by
  erw [dot_expand (n:=n)]
  simp [rbProgram,flowReward]
lemma row_bal (v : V n) (i : Fin n) :
    ((rbProgram D).matrix *ᵥ v) (rowEquiv n (.inl i)) =
      incoming (proj v) i + outgoing (proj v) i + (proj v).abandon i := by
  simp only [mulVec];erw [dot_expand (n:=n)]
  simp [rbProgram,rbCoefficient,add_mul,Finset.sum_add_distrib,ite_mul,incoming,outgoing]
  ring
def residual (i j : Fin n) (x : Flow n) :=
  match D.lifetime i with
  | .immediate => -x.edge i j
  | .exponential μ _ => D.arrivalRate j * x.abandon i - μ * x.edge i j
lemma row_rate (v : V n) (i j : Fin n) :
    ((rbProgram D).matrix *ᵥ v) (rowEquiv n (.inr (i,j))) =
      slack v i j - residual D i j (proj v) := by
  simp only [mulVec];erw [dot_expand (n:=n)]
  cases hl : D.lifetime i <;>
    simp [rbProgram,rbCoefficient,ite_mul,ite_and,residual,hl] <;> ring
lemma equations (v : V n) :
    (rbProgram D).matrix *ᵥ v = (rbProgram D).rhs ↔
    (∀ i, incoming (proj v) i + outgoing (proj v) i + (proj v).abandon i = D.arrivalRate i) ∧
    (∀ i j, slack v i j = residual D i j (proj v)) := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← row_bal D v i,h];simp [rbProgram]
    · intro i j
      rw [← sub_eq_zero,← row_rate D v i j,h]
      simp [rbProgram]
  · rintro ⟨a,b⟩
    funext r
    obtain ⟨i,rfl⟩ := (rowEquiv n).surjective r
    rcases i with i|⟨i,j⟩
    · rw [row_bal,a];simp [rbProgram]
    · rw [row_rate,b];simp [rbProgram]
lemma project {v : V n} (hf : (rbProgram D).feasible v) : rbFeasible D (proj v) := by
  obtain ⟨he,hv⟩ := hf
  obtain ⟨hbal,hsl⟩ := (equations D v).mp he
  have edge (i j) : 0 ≤ (proj v).edge i j := hv _
  refine ⟨edge,fun i => hv _,hbal,fun i j => ?_, fun _ => rfl⟩
  have h : 0 ≤ residual D i j (proj v) := hsl i j ▸ (show 0 ≤ slack v i j from hv _)
  cases hL : D.lifetime i <;> simp only [residual,hL,rateConstraint] at h ⊢
  · exact sub_nonneg.mp h
  exact le_antisymm (neg_nonneg.mp h) (edge i j)
def vector (x : Flow n) : V n := fun k => match (columnEquiv n).symm k with
  | .inl (i,j) => x.edge i j
  | .inr (.inl i) => x.abandon i
  | .inr (.inr (i,j)) => residual D i j x
lemma retract {x : Flow n} (hx : rbFeasible D x) : proj (vector D x) = x := by
  rcases x with ⟨e,a,u⟩
  have : u = fun _ => 0 := funext hx.2.2.2.2
  subst u;simp [proj,vector]
lemma lift {x : Flow n} (hx : rbFeasible D x) : (rbProgram D).feasible (vector D x) := by
  constructor
  · apply (equations D _).mpr
    rw [retract D hx]
    refine ⟨hx.2.2.1,fun i j => ?_⟩
    simp [slack,vector]
  intro k
  change 0 ≤ vector D x k
  obtain ⟨a,rfl⟩ := (columnEquiv n).surjective k
  rcases a with ⟨i,j⟩|i|⟨i,j⟩
  · simpa [vector] using hx.1 i j
  · simpa [vector] using hx.2.1 i
  have h := hx.2.2.2.1 i j
  cases hl : D.lifetime i <;> simp [vector,residual,rateConstraint,hl] at h ⊢ <;> linarith
def empty : Flow n := ⟨fun _ _ => 0,D.arrivalRate,fun _ => 0⟩
lemma empty_ok : rbFeasible D (empty D) := by
  refine ⟨fun _ _ => le_rfl, fun i => (D.positive i).le,fun i => ?_,fun i j => ?_,fun _ => rfl⟩
  · simp [empty,incoming,outgoing]
  cases D.lifetime i <;> simp [rateConstraint,empty, (mul_pos (D.positive j) (D.positive i)).le]
variable {D}
lemma in_nn {x : Flow n} (he : ∀ i j, 0 ≤ x.edge i j) (j : Fin n) : 0 ≤ incoming x j :=
  Finset.sum_nonneg fun i _ => he i j
lemma out_nn {x : Flow n} (he : ∀ i j, 0 ≤ x.edge i j) (i : Fin n) : 0 ≤ outgoing x i :=
  Finset.sum_nonneg fun j _ => he i j
lemma cap {x : Flow n} (hx : rbFeasible D x) (i j : Fin n) : x.edge i j ≤ D.arrivalRate i := by
  have h : x.edge i j ≤ outgoing x i := Finset.single_le_sum (fun k _ => hx.1 i k) (Finset.mem_univ j)
  linarith [hx.2.2.1 i,hx.2.1 i,in_nn hx.1 i]
variable (D)
lemma bounded : IsBoundedAbove (rbProgram D).matrix (rbProgram D).rhs (rbProgram D).objective := by
  refine ⟨∑ i, ∑ j, |D.reward i j| * D.arrivalRate i,fun v hv => ?_⟩
  rw [dot_obj D v,flowReward]
  have h := project D hv
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul (le_abs_self _) (cap h i j) (h.1 i j) (abs_nonneg _)
lemma optimal (O : LinearOracle) :
    rbFeasible D (solveRB O D) ∧ ∀ y, rbFeasible D y → flowReward D y ≤ flowReward D (solveRB O D) := by
  have h := O.correct (rbProgram D) ⟨_,lift D (empty_ok D)⟩ (bounded D)
  refine ⟨project D h.1,fun y hy => ?_⟩
  have h1 := h.2 _ (lift D hy)
  erw [dot_obj D, dot_obj D (O.solve (rbProgram D)),retract D hy] at h1
  exact h1
lemma optval (O : LinearOracle) : rbValue D = (flowReward D (solveRB O D) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro y
    exact EReal.coe_le_coe_iff.mpr ((optimal D O).2 _ y.property)
  exact le_iSup (fun y : {x : Flow n // rbFeasible D x} => (flowReward D y.val : EReal))
    ⟨_,(optimal D O).1⟩
end
end LP
end DynStochMatching.Reward
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ}
abbrev Active (n : ℕ) := Fin n × Fin n
def labelRate (D : Instance n) (x : Flow n) (i : Fin n) (lab : VertexLabel) : ℝ :=
  D.arrivalRate i * (((expMeasure 1).prod (expMeasure 1))
    {p | labelVertex D x i (Real.exp (-p.1)) (Real.exp (-p.2)) = lab}).toReal
def aRate (D : Instance n) (x : Flow n) (a : Active n) : ℝ :=
  labelRate D x a.1 (.active a.2.val)
def candidates (x : Flow n) (j : Fin n) (B : Finset (Fin n)) : Finset (Active n) :=
  Finset.univ.filter fun a => a.1 ∈ B ∧ a.2.val < (support x a.1).length ∧
    j ∈ compatibility x a.1 a.2.val
structure Quality (D : Instance n) (x : Flow n) : Prop where
  edge : ∀ i j, 0 ≤ x.edge i j
  incoming_le : ∀ j, incoming x j ≤ passiveRate x j
  reward : ∀ i j, 0 < x.edge i j → 0 ≤ D.reward i j
  death : ∀ i j, 0 < x.edge i j → 0 < finiteDeathRate (D.lifetime i)
  passive : ∀ j, labelRate D x j .passive = passiveRate x j
  mass : ∀ j B, (∑ i ∈ B, x.edge i j) ≤ passiveRate x j *
      ∑ a ∈ candidates x j B, aRate D x a / decompositionDenominator D x a.1 a.2.val
structure Guarantee (D : Instance n) (x : Flow n) : Prop where
  quality : Quality D x
  general : rbValue D ≤ ((4 * flowReward D x : ℝ) : EReal)
  bip : (∃ side, IsBipartition D side) → rbValue D ≤ ((2 * flowReward D x : ℝ) : EReal)
  asym : (∃ side, IsAsymmetric D side) → rbValue D ≤ ((flowReward D x : ℝ) : EReal)
abbrev State (n : ℕ) := Fin n → ℕ
abbrev Batch (n : ℕ) := Fin n → Fin n → ℕ
def deg (b : Batch n) (i : Fin n) := (∑ j, b i j) + ∑ j, b j i
def earn (D : Instance n) (b : Batch n) : ℝ := ∑ i, ∑ j, D.reward i j * b i j
def normal (D : Instance n) (s : State n) : State n :=
  fun i => if D.lifetime i = .immediate then 0 else s i
def residual (D : Instance n) (s : State n) (b : Batch n) := normal D (s - deg b)
def incr {α : Type} [DecidableEq α] (s : α → ℕ) (i : α) := Function.update s i (s i + 1)
def decr {α : Type} [DecidableEq α] (s : α → ℕ) (i : α) := Function.update s i (s i - 1)
def gen (D : Instance n) (V : State n → ℝ) (s : State n) : ℝ :=
  (∑ i, D.arrivalRate i * (V (incr s i) - V s)) +
  ∑ i, finiteDeathRate (D.lifetime i) * s i * (V (decr s i) - V s)
structure Bellman (D : Instance n) where
  g : ℝ
  V : State n → ℝ
  R : ℝ
  rule : State n → Batch n
  zero : V 0 = 0
  nonneg : 0 ≤ R
  lip : ∀ s i, V s ≤ V (incr s i) ∧ V (incr s i) ≤ V s + R
  wait : ∀ s, normal D s = s → gen D V s ≤ g
  act : ∀ s b, deg b ≤ s → earn D b + V (residual D s b) ≤ V s
  legal : ∀ s, deg (rule s) ≤ s
  tight : ∀ s, earn D (rule s) + V (residual D s (rule s)) = V s
  next : ∀ s, gen D V (residual D s (rule s)) = g
  init : gen D V 0 = g
end
end DynCore
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}
def allowed (D : Instance n) (x : Flow n) (i j : Fin n) := if 0 ≤ D.reward i j then x.edge i j else 0
lemma opt_pos (O : LinearOracle) (D : Instance n) (i j : Fin n) (hij : 0 < (solveRB O D).edge i j) :
    0 ≤ D.reward i j := by
  let u := solveRB O D
  obtain ⟨h,ho⟩ := optimal D O
  change rbFeasible D u at h
  let v : Flow n := ⟨allowed D u,fun i => 0,fun i => 0⟩
  let y : Flow n := ⟨v.edge,fun i => D.arrivalRate i - incoming v i - outgoing v i,fun _ => 0⟩
  have le (a b) : y.edge a b ≤ u.edge a b := by
    change allowed _ _ a b ≤ _
    unfold allowed;split
    · exact le_rfl
    exact h.1 _ _
  have ge (a b) : 0 ≤ y.edge a b := by
    change 0 ≤ allowed _ _ a b
    unfold allowed;split
    · exact h.1 _ _
    exact le_rfl
  have ha (a) : u.abandon a ≤ y.abandon a := by
    have hl : incoming v a ≤ incoming u a := Finset.sum_le_sum fun b _ => le b a
    have hr : outgoing v a ≤ outgoing u a := Finset.sum_le_sum fun b _ => le a b
    change _ ≤ D.arrivalRate a - incoming v a - outgoing v a
    linarith [h.2.2.1 a]
  have hy : rbFeasible D y := by
    refine ⟨ge,fun a => (h.2.1 _).trans (ha a),?_,?_,fun _ => rfl⟩
    · intro a
      change incoming v a + outgoing v a + (D.arrivalRate a - incoming v a - outgoing v a)=_
      ring
    intro a b
    have ht := h.2.2.2.1 a b
    cases e : D.lifetime a with
    | immediate =>
      rw [e] at ht
      change u.edge a b=0 at ht
      exact le_antisymm ((le a b).trans ht.le) (ge a b)
    | exponential μ hp =>
      rw [e] at ht
      exact (mul_le_mul_of_nonneg_left (le a b) hp.le).trans
        (le_trans ht (mul_le_mul_of_nonneg_left (ha a) (D.positive b).le))
  by_contra! hn
  apply not_lt_of_ge (ho y hy)
  have he (a b) : D.reward a b * u.edge a b ≤ D.reward a b * y.edge a b := by
    change _ ≤ _ * allowed D u a b
    unfold allowed;split
    · exact le_rfl
    · rw [mul_zero];exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (h.1 a b)
  unfold flowReward
  apply Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun b _ => he a b))
  refine ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun b _ => he i b) ⟨j,Finset.mem_univ _,?_⟩⟩
  change _ < D.reward i j * allowed D u i j
  rw [allowed,if_neg (not_le_of_gt hn),mul_zero]
  exact mul_neg_of_neg_of_pos hn hij
lemma quarter (h : rbFeasible D x) : qbFeasible D (quarterFlow D x) ∧
    flowReward D x = 4*flowReward D (quarterFlow D x) := by
  have hi (i) : incoming (quarterFlow D x) i=incoming x i/4 := by
    simp [incoming,quarterFlow,Finset.sum_div]
  have he (i) : outgoing (quarterFlow D x) i=outgoing x i/4 := by
    simp [outgoing,quarterFlow,Finset.sum_div]
  have hp (i) : passiveRate (quarterFlow D x) i=D.arrivalRate i/2 := by
    change D.arrivalRate i/2 - incoming x i/4 + incoming (quarterFlow D x) i=_
    rw [hi];ring
  constructor
  · refine ⟨fun i j => div_nonneg (h.1 i j) (by norm_num : (0:ℝ) ≤ 4),?_,?_,?_⟩
    · intro i
      simp only [quarterFlow]
      constructor <;> linarith [h.2.2.1 i,h.2.1 i,in_nn h.1 i,out_nn h.1 i]
    · intro i;rw [hi,he];simp only [quarterFlow];ring
    · intro i j
      have h1 := h.2.2.2.1 i j
      have h2 : x.abandon i ≤ D.arrivalRate i - outgoing x i/2 := by
        linarith [h.2.2.1 i,in_nn h.1 i,out_nn h.1 i]
      rw [hp]
      cases e : D.lifetime i <;> simp only [e,rateConstraint,quarterFlow] at h1 ⊢
      · linarith [mul_le_mul_of_nonneg_left h2 (D.positive j).le]
      · rw [h1,zero_div]
  · simp only [flowReward,quarterFlow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
lemma bip (h : rbFeasible D x) (s : Fin n → Bool) : qbFeasible D (bipartiteFlow D x s) ∧
    flowReward D (bipartiteFlow D x s)=directedReward D x s := by
  let y := bipartiteFlow D x s
  have hl (i j) : y.edge i j ≤ x.edge i j := by
    simp only [y,bipartiteFlow];split <;> first | exact le_rfl | exact h.1 i j
  have ha (i) : 0 ≤ y.abandon i ∧ y.abandon i ≤ x.abandon i := by
    simp only [y,bipartiteFlow];split <;> simp [h.2.1 i]
  have eq (i) : y.unused i = D.arrivalRate i - y.abandon i - incoming y i - outgoing y i := rfl
  constructor
  · change qbFeasible D y
    refine ⟨?_,?_,?_,?_⟩
    · intro i j;simp only [y,bipartiteFlow];split <;> first | exact h.1 i j | exact le_rfl
    · intro i
      have l : incoming y i ≤ incoming x i := Finset.sum_le_sum fun j _ => hl j i
      have r : outgoing y i ≤ outgoing x i := Finset.sum_le_sum fun j _ => hl i j
      exact ⟨(ha i).1,by rw [eq];linarith [(ha i).2,h.2.2.1 i]⟩
    · intro i;rw [eq];ring
    intro i j
    by_cases he : s i = true ∧ s j = false
    · have po : outgoing y j=0 := by simp [y,outgoing,bipartiteFlow,he.2]
      have hp : passiveRate y j=D.arrivalRate j := by
        change y.unused j+incoming y j=_
        rw [eq,po,show y.abandon j=0 by simp [y,bipartiteFlow,he.2]];ring
      rw [hp];simpa [y,bipartiteFlow,he.1,he.2] using h.2.2.2.1 i j
    · have hj : 0 ≤ passiveRate y j := by
        change 0 ≤ y.unused j+incoming y j
        rw [eq]
        have r : outgoing y j ≤ outgoing x j := Finset.sum_le_sum fun k _ => hl j k
        linarith [h.2.2.1 j,(ha j).2,in_nn h.1 j]
      rw [show y.edge i j=0 by simp [y,bipartiteFlow,he]]
      cases D.lifetime i <;> simp [rateConstraint,mul_nonneg hj (ha i).1]
  · simp [flowReward,bipartiteFlow,directedReward,mul_ite]
end Static
end DynCore
end
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}
lemma canonical :
    match canonicalPartition D with
    | none => ¬ ∃ s, IsBipartition D s
    | some s => IsBipartition D s := by
  unfold canonicalPartition
  cases h : (List.range (2^n)).find? (fun k => decide (IsBipartition D (fun i => k.testBit i.val))) with
  | some k => have hh := List.find?_some h; exact of_decide_eq_true hh
  | none =>
    change ¬ ∃ s, IsBipartition D s
    rintro ⟨s,hs⟩
    let a := List.ofFn s
    let v := BitVec.ofBoolListLE a
    have hv : v.toNat < 2^n := by simpa [a] using v.isLt
    have he : (fun i : Fin n => v.toNat.testBit i.val) = s := by
      funext i
      change v.getLsbD i.val=_
      rw [BitVec.getLsbD_ofBoolListLE]
      simp [a,List.getD]
    apply List.find?_eq_none.mp h _ (List.mem_range.mpr hv)
    exact decide_eq_true (he.symm ▸ hs : IsBipartition D (fun i : Fin n => v.toNat.testBit i.val))
lemma directed_half (x : Flow n) {s : Fin n → Bool} (hs : IsBipartition D s) :
    flowReward D x ≤ 2*directedReward D x (orientSide D x s) := by
  have h : flowReward D x=directedReward D x s + directedReward D x (fun i => !(s i)) := by
    unfold flowReward directedReward
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : D.reward i j=0
    · simp [e]
    have := hs i j e
    cases hi : s i <;> cases hj : s j <;> simp_all
  unfold orientSide
  split <;> linarith
lemma finite_eq {s : Fin n → Bool} (hs : IsAsymmetric D s) : finiteSide D = s := by
  funext i
  cases h : s i with
  | true =>
    obtain ⟨μ,hμ,e⟩ := (hs.2 i).2 h
    simp [finiteSide,e]
  | false => simp [finiteSide,(hs.2 i).1 h]
lemma direct_all (h : rbFeasible D x) {s : Fin n → Bool} (hs : IsAsymmetric D s) :
    directedReward D x (finiteSide D) = flowReward D x := by
  rw [finite_eq hs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : D.reward i j = 0
  · simp [he]
  have hne := hs.1 i j he
  cases hi : s i with
  | true => simp [hi,show s j=false by cases hj : s j <;> simp_all]
  | false =>
    have ht := h.2.2.2.1 i j
    rw [(hs.2 i).1 hi] at ht
    change x.edge i j=0 at ht
    simp [ht]
lemma no_edges (h : IsOrdinary D) {s : Fin n → Bool} (hs : IsAsymmetric D s) (x : Flow n) :
    flowReward D x=0 := by
  have ht (i) : s i=true := by
    obtain ⟨μ,hμ,e⟩ := h i
    cases hi : s i
    · rw [(hs.2 i).1 hi] at e;cases e
    rfl
  have he (i j) : D.reward i j=0 := by
    by_contra hn
    exact hs.1 i j hn ((ht i).trans (ht j).symm)
  simp [flowReward,he]
structure Selected (D : Instance n) (x : Flow n) : Prop where
  qb : qbFeasible D x
  pos : ∀ i j, 0 < x.edge i j → 0 ≤ D.reward i j
  gen : rbValue D ≤ ((4*flowReward D x : ℝ) : EReal)
  bip : (∃ s, IsBipartition D s) → rbValue D ≤ ((2*flowReward D x : ℝ) : EReal)
  asym : (∃ s, IsAsymmetric D s) → rbValue D ≤ ((flowReward D x : ℝ) : EReal)
lemma select (O : LinearOracle) (D : Instance n) (h : sourceDomain D) : Selected D (chosenFlow O D) := by
  let u := solveRB O D
  have hu : rbFeasible D u := (optimal D O).1
  have op : rbValue D = (flowReward D u : EReal) := optval D O
  have nn : 0 ≤ flowReward D u := by
    have g := (optimal D O).2 _ (empty_ok D)
    simpa [empty,flowReward,u] using g
  have pos (s : Fin n → Bool) (i j) (hp : 0 < (bipartiteFlow D u s).edge i j) : 0 ≤ D.reward i j := by
    simp only [bipartiteFlow] at hp
    split at hp
    · exact opt_pos O D i j hp
    · exact False.elim (lt_irrefl _ hp)
  unfold chosenFlow
  by_cases ha : IsOrdinary D
  · have hc := canonical (D:=D)
    cases e : canonicalPartition D with
    | none =>
      rw [e] at hc
      simp only [if_pos ha,e]
      obtain ⟨a,b⟩ := quarter hu
      refine ⟨a,fun i j hi => opt_pos O D i j ?_,?_,fun k => False.elim (hc k),?_⟩
      · change 0 < u.edge i j /4 at hi
        change 0 < u.edge i j
        linarith
      · exact (op.trans (congrArg (fun a : ℝ => (a : EReal)) b)).le
      rintro ⟨s,hs⟩
      exact False.elim (hc ⟨s,hs.1⟩)
    | some s =>
      rw [e] at hc
      simp only [if_pos ha,e]
      obtain ⟨a,b⟩ := bip hu (orientSide D u s)
      have he := directed_half u (s:=s) (D:=D) hc
      rw [←b] at he
      refine ⟨a,pos _,?_,fun _ => ?_,?_⟩
      · rw [op];apply EReal.coe_le_coe_iff.mpr
        change flowReward D u ≤ 4*flowReward D (bipartiteFlow D u (orientSide D u s))
        linarith
      · rw [op];exact EReal.coe_le_coe_iff.mpr he
      rintro ⟨v,hv⟩
      rw [op,no_edges ha hv,no_edges ha hv]
  · obtain ⟨s,hs⟩ := h.resolve_left ha
    simp only [if_neg ha]
    obtain ⟨a,b⟩ := bip hu (finiteSide D)
    rw [direct_all hu hs] at b
    refine ⟨a,pos _,?_,fun _ => ?_,fun _ => ?_⟩
    all_goals rw [op];apply EReal.coe_le_coe_iff.mpr
    all_goals unfold u at *;linarith
end Static
end DynCore
end
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}
variable {i j : Fin n} {l m : ℕ}
lemma pass_ge (h : qbFeasible D x) (j : Fin n) : incoming x j ≤ passiveRate x j :=
  le_add_of_nonneg_left (h.2.1 j).2
lemma pass_nn (h : qbFeasible D x) (j : Fin n) : 0 ≤ passiveRate x j :=
  (in_nn h.1 j).trans (pass_ge h j)
lemma pass_pos (h : qbFeasible D x) (e : 0 < x.edge i j) : 0 < passiveRate x j :=
  e.trans_le ((show x.edge i j ≤ incoming x j from Finset.single_le_sum
    (fun k _ => h.1 k j) (Finset.mem_univ i)).trans (pass_ge h j))
lemma pass_le (h : qbFeasible D x) (j : Fin n) :
    passiveRate x j + outgoing x j + x.abandon j = D.arrivalRate j := by
  change x.unused j+incoming x j+_+_ = _
  linarith [h.2.2.1 j]
lemma death_pos (h : qbFeasible D x) (e : 0 < x.edge i j) : 0 < finiteDeathRate (D.lifetime i) := by
  have ht := h.2.2.2 i j
  cases a : D.lifetime i with
  | exponential μ hm => exact hm
  | immediate => rw [a] at ht;exact False.elim (e.ne' ht)
lemma sup_mem : j ∈ support x i ↔ 0 < x.edge i j := by simp [support]
lemma sup_len (x : Flow n) (i : Fin n) : (support x i).length ≤ n := by
  simp only [support,List.length_mergeSort]
  exact (List.length_filter_le _ _).trans (List.length_finRange.le)
lemma sup_unique (x : Flow n) (i : Fin n) : (support x i).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)
lemma sup_order {k : ℕ} (hl : l < (support x i).length) (hk : k < (support x i).length) (hle : l < k) :
    x.edge i (support x i)[k] / passiveRate x (support x i)[k] ≤
      x.edge i (support x i)[l] / passiveRate x (support x i)[l] := by
  have h : (support x i).Pairwise
      (fun a b => decide (x.edge i a / passiveRate x a ≥ x.edge i b / passiveRate x b) = true) := by
    apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq];intros;order
    · simp only [Bool.or_eq_true,decide_eq_true_eq];intro a b;exact le_total _ _
  exact of_decide_eq_true (List.pairwise_iff_getElem.mp h _ _ hl hk hle)
lemma comp_iff {k : ℕ} (hk : k < (support x i).length) :
    (support x i)[k] ∈ compatibility x i l ↔ k ≤ l := by
  rw [compatibility,List.mem_toFinset,List.mem_take_iff_getElem]
  constructor
  · rintro ⟨r,hr,he⟩
    have ht := List.nodup_iff_injective_getElem.mp (sup_unique x i)
      (a₁:=⟨r,by omega⟩) (a₂:=⟨k,hk⟩) he
    have : r=k := congrArg Fin.val ht
    omega
  exact fun h => ⟨k,by omega,rfl⟩
lemma den_pos (h : qbFeasible D x) (hl : l < (support x i).length) :
    0 < decompositionDenominator D x i l := by
  have e := sup_mem.mp (List.getElem_mem hl)
  exact add_pos_of_pos_of_nonneg (death_pos h e)
    (Finset.sum_nonneg fun j _ => pass_nn h j)
lemma back_eval (F : ℕ → (ℕ → ℝ) → ℝ)
    (hF : ∀ l a b, (∀ q, l < q → a q=b q) → F l a=F l b)
    (L : List ℕ) (hs : L.Pairwise (· < ·)) (a : ℕ → ℝ) :
    let y := L.foldr (fun l v => Function.update v l (F l v)) a
    ∀ l ∈ L, y l = F l y := by
  induction L with
  | nil => simp
  | cons k L ih =>
    obtain ⟨hk,hl⟩ := List.pairwise_cons.mp hs
    let v := L.foldr (fun l v => Function.update v l (F l v)) a
    change ∀ l ∈ k::L, Function.update v k (F k v) l = F l (Function.update v k (F k v))
    intro l h
    rcases List.mem_cons.mp h with rfl|h
    · rw [Function.update_self];apply hF;intro q hq;rw [Function.update_of_ne (by omega : q ≠ l)]
    have hkl := hk l h
    rw [Function.update_of_ne hkl.ne']
    exact (ih hl l h).trans (hF _ _ _ fun q hq => by rw [Function.update_of_ne (by omega : q ≠ k)])
def weight (D : Instance n) (x : Flow n) (i : Fin n) (l : ℕ) :=
    decomposition D x i l / decompositionDenominator D x i l
def suffixW (D : Instance n) (x : Flow n) (i : Fin n) (l : ℕ) :=
    ∑ q ∈ (Finset.range (support x i).length).filter (l ≤ ·), weight D x i q
lemma dec_eq (hl : l < (support x i).length) :
    let j := (support x i)[l]
    decomposition D x i l = decompositionDenominator D x i l / passiveRate x j *
      (x.edge i j - passiveRate x j*suffixW D x i (l+1)) := by
  let L := support x i
  let F := fun l (a : ℕ → ℝ) => match L[l]? with
    | none => a l
    | some j => decompositionDenominator D x i l / passiveRate x j *
        (x.edge i j - ∑ q ∈ (Finset.range L.length).filter (fun q => l < q),
          passiveRate x j / decompositionDenominator D x i q * a q)
  let G := fun l (a : ℕ → ℝ) => if l < L.length then F l a else 0
  have hG : ∀ l a b, (∀ q, l < q → a q=b q) → G l a=G l b := by
    intro k a b h
    by_cases hk : k < L.length
    · simp only [G,hk,if_true,F,List.getElem?_eq_getElem hk]
      congr 2
      exact Finset.sum_congr rfl fun q hq => by rw [h _ (Finset.mem_filter.mp hq).2]
    simp [G,hk]
  have h0 : decomposition D x i = (List.range L.length).foldr
      (fun k a => Function.update a k (G k a)) (fun _ => 0) := by
    unfold decomposition
    generalize he : List.range (support x i).length = r
    have h : ∀ k ∈ r, k < L.length := by rw [←he];exact fun k hk => List.mem_range.mp hk
    clear he
    induction r with
    | nil => rfl
    | cons k r ih =>
      have hk := h k (by simp)
      simp only [List.foldr_cons]
      rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      simp only [G,hk,if_true,F,L, List.getElem?_eq_getElem (show k < (support x i).length from hk)]
  have hv : decomposition D x i l=G l (decomposition D x i) := by
    rw [h0]
    exact back_eval G hG _ List.pairwise_lt_range _ l (List.mem_range.mpr hl)
  apply hv.trans
  simp only [G, F,L, hl,if_true,List.getElem?_eq_getElem hl,suffixW, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun q _ => by unfold weight;ring
end Static
end DynCore
end
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}
variable {i j : Fin n} {l k : ℕ}
lemma suffix_step (hl : l < (support x i).length) :
    suffixW D x i l=weight D x i l+suffixW D x i (l+1) := by
  let m := (support x i).length
  have he : (Finset.range m).filter (l ≤ ·) = insert l ((Finset.range m).filter (l+1 ≤ ·)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_range]
    unfold m;omega
  unfold suffixW
  rw [he,Finset.sum_insert (by simp)]
lemma suffix_eq (h : qbFeasible D x) (hl : l < (support x i).length) :
    let j := (support x i)[l]
    suffixW D x i l=x.edge i j/passiveRate x j := by
  have hp := pass_pos h (sup_mem.mp (List.getElem_mem hl))
  have hd := den_pos h hl
  rw [suffix_step hl, weight,dec_eq hl]
  dsimp only
  field_simp
  ring
lemma suffix_zero (hl : (support x i).length ≤ l) : suffixW D x i l = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp at hj
  omega
lemma dec_nn (h : qbFeasible D x) (hl : l < (support x i).length) :
    0 ≤ decomposition D x i l := by
  have he := suffix_step (D:=D) hl
  have hm : suffixW D x i (l+1) ≤ suffixW D x i l := by
    rw [suffix_eq h hl]
    by_cases ht : l+1 < (support x i).length
    · rw [suffix_eq h ht];exact sup_order hl ht (by omega)
    rw [suffix_zero (not_lt.mp ht)]
    exact div_nonneg (h.1 _ _) (pass_nn h _)
  have hw : 0 ≤ weight D x i l := by linarith
  unfold weight at hw;rw [le_div_iff₀ (den_pos h hl),zero_mul] at hw;exact hw
lemma recover (h : qbFeasible D x) (i j : Fin n) :
    (∑ l ∈ Finset.range (support x i).length,
      if j ∈ compatibility x i l then passiveRate x j * weight D x i l else 0) = x.edge i j := by
  by_cases e : 0 < x.edge i j
  · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp (sup_mem.mpr e)
    simp_rw [comp_iff hk]
    rw [←Finset.sum_filter,←Finset.mul_sum]
    change _ * suffixW D x i k=_
    rw [suffix_eq h hk,mul_div_cancel₀ _ (pass_pos h e).ne']
  rw [le_antisymm (not_lt.mp e) (h.1 i j)]
  refine Finset.sum_eq_zero fun l _ => if_neg fun he => e (sup_mem.mp ?_)
  exact List.mem_of_mem_take (List.mem_toFinset.mp he)
lemma mass_id (h : qbFeasible D x) (i : Fin n) :
    activeMass D x i = finiteDeathRate (D.lifetime i)*suffixW D x i 0+outgoing x i := by
  unfold activeMass
  have he (l) (hl : l ∈ Finset.range (support x i).length) :
      decomposition D x i l = finiteDeathRate (D.lifetime i)*weight D x i l +
        ∑ j, if j ∈ compatibility x i l then passiveRate x j * weight D x i l else 0 := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter, Finset.univ_inter,
      ←Finset.sum_mul,←add_mul]
    change _=decompositionDenominator D x i l*weight D x i l
    rw [weight,mul_div_cancel₀ _ (den_pos h (Finset.mem_range.mp hl)).ne']
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm (s:=Finset.range _)]
  simp only [recover h,suffixW,Nat.zero_le,Finset.filter_true,outgoing]
lemma mass_le (h : qbFeasible D x) (i : Fin n) :
    activeMass D x i ≤ D.arrivalRate i-passiveRate x i := by
  rw [mass_id h]
  have ht : finiteDeathRate (D.lifetime i)*suffixW D x i 0 ≤ x.abandon i := by
    by_cases hl : 0 < (support x i).length
    · rw [suffix_eq h hl]
      have hp := pass_pos h (sup_mem.mp (List.getElem_mem hl))
      have hr := h.2.2.2 i (support x i)[0]
      have hd := death_pos h (sup_mem.mp (List.getElem_mem hl))
      rw [←mul_div_assoc,div_le_iff₀ hp,mul_comm (x.abandon i)]
      cases he : D.lifetime i <;> simp [he,finiteDeathRate,rateConstraint] at hd hr ⊢
      exact hr
    rw [suffix_zero (not_lt.mp hl),mul_zero]
    exact (h.2.1 _).1
  linarith [pass_le h i]
end Static
end DynCore
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
abbrev Seed := ℕ × ℕ
abbrev unitLaw := expMeasure 1
instance unit_prob : IsProbabilityMeasure unitLaw := isProbabilityMeasure_expMeasure (by norm_num)
instance seed_prob : IsProbabilityMeasure seedLaw := by unfold seedLaw;infer_instance
def setAt (i : Seed) (ω : RandomSeeds) (x : ℝ) := Function.update ω i x
@[fun_prop] lemma measurable_setAt (i : Seed) :
    Measurable (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases e : j=i
  · simp [setAt,e]
    exact measurable_snd
  simp [setAt,Function.update_of_ne e]
  fun_prop
lemma pres_setAt (i : Seed) :
    MeasurePreserving (fun p : RandomSeeds × ℝ => setAt i p.1 p.2)
      (seedLaw.prod unitLaw) seedLaw := by
  refine ⟨measurable_setAt i, Measure.eq_infinitePi (fun _ : Seed => unitLaw) ?_⟩
  intro s t h
  rw [Measure.map_apply (measurable_setAt i) (MeasurableSet.pi s.countable_toSet fun j hj => h j)]
  have hM (u : Finset Seed) : seedLaw ((u : Set Seed).pi t) = ∏ j ∈ u, unitLaw (t j) :=
    Measure.infinitePi_pi (fun _ : Seed => unitLaw) (fun j _ => h j)
  by_cases hi : i ∈ s
  · have he : (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) ⁻¹' (s : Set Seed).pi t =
        ((s.erase i : Finset Seed) : Set Seed).pi t ×ˢ t i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro hp
        exact ⟨fun j hj => by simpa [setAt,Function.update_of_ne hj.1] using hp j hj.2,
          by simpa [setAt] using hp i hi⟩
      · rintro ⟨ha, hb⟩ j hj
        by_cases e : j = i
        · subst j; simpa [setAt] using hb
        · simpa [setAt,Function.update_of_ne e] using ha j ⟨e,hj⟩
    rw [he, Measure.prod_prod, hM, Finset.prod_erase_mul _ _ hi]
  have he : (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) ⁻¹' (s : Set Seed).pi t =
        (s : Set Seed).pi t ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp [setAt,Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  rw [he, Measure.prod_prod, hM, measure_univ, mul_one]
lemma tail {x : ℝ} (hx : 0 ≤ x) : unitLaw.real (Set.Ioi x) = Real.exp (-x) := by
  rw [←Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq (by norm_num), if_pos hx, one_mul]
  ring
theorem coin {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((expMeasure 1) {x : ℝ | Real.exp (-x) < u}).toReal = u := by
  rcases hu.eq_or_lt with e|hu
  · subst u
    simp [Real.exp_pos, not_lt_of_ge (Real.exp_pos _).le]
  have h : {x : ℝ | Real.exp (-x) < u} = Set.Ioi (-Real.log u) := by
    ext x; simp only [Set.mem_setOf_eq,Set.mem_Ioi]
    rw [←Real.exp_log hu,Real.log_exp,Real.exp_lt_exp];constructor <;>intro h <;>linarith
  rw [h,←measureReal_def,tail (neg_nonneg.mpr (Real.log_nonpos hu.le hu')),neg_neg,Real.exp_log hu]
lemma cat_spec {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin n) {u : ℝ}
    (hu : 0 ≤ u) :
    categorical n p u = some i ↔
      u < ∑ j ∈ Finset.Iic i, p j ∧ ¬u < ∑ j ∈ Finset.Iio i, p j := by
  have he (b : Fin n) : (Finset.univ.filter fun j => j ≤ b) = Finset.Iic b := by ext; simp
  have ha (a b : List (Fin n)) (h : List.finRange n = a ++ i :: b) (j : Fin n) :
      j ∈ a ↔ j < i := by
    have H := List.pairwise_lt_finRange n
    rw [h,List.pairwise_append,List.pairwise_cons] at H
    refine ⟨fun hj => H.2.2 j hj i (by simp),fun hj => ?_⟩
    have hm := List.mem_finRange j
    rw [h,List.mem_append,List.mem_cons] at hm
    exact hm.resolve_right (fun e => hj.not_ge (e.elim Eq.ge fun e' => (H.2.1.1 j e').le))
  simp only [categorical,List.find?_eq_some_iff_append, decide_eq_true_eq, he,
    Bool.not_eq_true',decide_eq_false_iff_not]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,b,h,hb⟩
    by_cases hi : (Finset.Iio i).Nonempty
    · let j := (Finset.Iio i).max' hi
      have hj : j < i := Finset.mem_Iio.mp (Finset.max'_mem _ hi)
      have h' : Finset.Iio i = Finset.Iic j := by
        ext k
        exact ⟨fun hk => Finset.mem_Iic.mpr (Finset.le_max' _ _ hk),
          fun hk => Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hj)⟩
      rw [h'];exact hb j ((ha a b h j).mpr hj)
    rw [Finset.not_nonempty_iff_eq_empty.mp hi,Finset.sum_empty]; exact hu.not_gt
  · intro h
    obtain ⟨a,b,e⟩ := List.append_of_mem (List.mem_finRange i)
    refine ⟨a,b,e, fun j hj hlt => h (lt_of_lt_of_le hlt ?_)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt ((ha a b e j).mp hj)))
      (fun k _ _ => hp k)
theorem cat_prob {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (i : Fin n) :
    ((expMeasure 1) {x : ℝ | categorical n p (Real.exp (-x)) = some i}).toReal = p i := by
  let L (s : Finset (Fin n)) := {x : ℝ | Real.exp (-x) < ∑ j ∈ s, p j}
  have hL (s : Finset (Fin n)) : unitLaw.real (L s) = ∑ j ∈ s, p j :=
    coin (Finset.sum_nonneg fun j _ => hp j)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun j _ _ => hp j).trans hs.le)
  have e : {x : ℝ | categorical n p (Real.exp (-x)) = some i} =
      L (Finset.Iic i) \ L (Finset.Iio i) := by
    ext x;exact cat_spec hp i (Real.exp_pos _).le
  have hsub : L (Finset.Iio i) ⊆ L (Finset.Iic i) := fun _ hx =>
    lt_of_lt_of_le hx (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Iio_subset_Iic_self) (fun j _ _ => hp j))
  rw [e, ←measureReal_def, measureReal_diff hsub
    (measurableSet_lt (by fun_prop) measurable_const),hL,hL,Finset.Iic_eq_cons_Iio,
    Finset.sum_cons,add_sub_cancel_right]
lemma pos_seed : ∀ᵐ x ∂unitLaw, 0 < x := by
  rw [ae_iff_prob_eq_one (show Measurable (fun x : ℝ => 0 < x) by fun_prop)]
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact (tail (x:=0) le_rfl).trans (by simp)
lemma pos_all : ∀ᵐ ω ∂seedLaw, ∀ i, 0 < ω i := by
  rw [ae_all_iff];intro i
  have h := (pres_setAt i).quasiMeasurePreserving
  have hp : MeasurePreserving (fun ω : RandomSeeds => ω i) seedLaw unitLaw :=
    measurePreserving_eval_infinitePi (fun _ : Seed => unitLaw) i
  exact hp.quasiMeasurePreserving.ae pos_seed
end
end DynCore
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}
lemma pass_prob (h : qbFeasible D x) (i : Fin n) :
    (unitLaw {y : ℝ | Real.exp (-y) < passiveRate x i / D.arrivalRate i}).toReal =
      passiveRate x i / D.arrivalRate i := by
  apply coin (div_nonneg (pass_nn h _) (D.positive _).le)
  rw [div_le_iff₀ (D.positive i)]
  linarith [pass_le h i,(h.2.1 i).1,out_nn h.1 i]
lemma label_pass (h : qbFeasible D x) (i : Fin n) :
    labelRate D x i .passive=passiveRate x i := by
  have he : {p : ℝ × ℝ | labelVertex D x i (Real.exp (-p.1)) (Real.exp (-p.2)) = .passive} =
      {y : ℝ | Real.exp (-y) < passiveRate x i / D.arrivalRate i} ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_prod,Set.mem_univ,and_true,labelVertex]
    split_ifs <;> simp_all
    split <;> simp <;> assumption
  unfold labelRate
  rw [he,Measure.prod_prod,ENNReal.toReal_mul,pass_prob h,measure_univ,ENNReal.toReal_one,mul_one]
  exact mul_div_cancel₀ _ (D.positive i).ne'
lemma active_ge (h : qbFeasible D x) (i : Fin n) (l : ℕ) (hl : l < (support x i).length) :
    decomposition D x i l ≤ labelRate D x i (.active l) := by
  let m := (support x i).length
  let f : Fin m → ℝ := fun k => decomposition D x i k / activeMass D x i
  have hn := dec_nn h hl
  have hm : decomposition D x i l ≤ activeMass D x i :=
    Finset.single_le_sum (fun q hq => dec_nn h (Finset.mem_range.mp hq)) (Finset.mem_range.mpr hl)
  by_cases hz : activeMass D x i=0
  · exact (hm.trans hz.le).trans (mul_nonneg (D.positive i).le ENNReal.toReal_nonneg)
  have hp := lt_of_le_of_ne (hn.trans hm) (Ne.symm hz)
  have hf (k : Fin m) : 0 ≤ f k := div_nonneg (dec_nn h k.isLt) hp.le
  have hs : ∑ k, f k=1 := by
    unfold f
    rw [←Finset.sum_div,Fin.sum_univ_eq_sum_range (fun k => decomposition D x i k)]
    exact div_self hz
  let E := {y : ℝ | Real.exp (-y) < passiveRate x i / D.arrivalRate i}
  let U := {y : ℝ | categorical m f (Real.exp (-y)) = some ⟨l,hl⟩}
  have e : {p : ℝ × ℝ | labelVertex D x i (Real.exp (-p.1)) (Real.exp (-p.2)) = .active l} =
      Eᶜ ×ˢ U := by
    ext p
    have he : (support x i).isEmpty=false := by
      rw [List.isEmpty_eq_false_iff]
      intro he;rw [he] at hl;simp at hl
    simp only [E,U,Set.mem_setOf_eq,Set.mem_prod,Set.mem_compl_iff,labelVertex,hz,he,Bool.false_eq_true,
      or_self,if_false]
    by_cases g : Real.exp (-p.1) < passiveRate x i / D.arrivalRate i
    · simp [g]
    rw [if_neg g,and_iff_right g]
    unfold f m
    split <;> rename_i eq <;> simp [eq,Fin.ext_iff]
  have hu : (unitLaw U).toReal = f ⟨l,hl⟩ := cat_prob hf hs _
  have hc : (unitLaw Eᶜ).toReal = 1 - passiveRate x i / D.arrivalRate i := by
    have hr : MeasurableSet E := measurableSet_lt (by fun_prop) measurable_const
    rw [←measureReal_def,measureReal_compl hr,probReal_univ,measureReal_def,pass_prob h]
  unfold labelRate
  rw [e,Measure.prod_prod,ENNReal.toReal_mul,hc,hu]
  change _ ≤ _ * (_ * (decomposition D x i l/activeMass D x i))
  rw [←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ (D.positive i).ne']
  exact (show decomposition D x i l = activeMass D x i * (decomposition D x i l/activeMass D x i)
    from (mul_div_cancel₀ _ hz).symm).le.trans (mul_le_mul_of_nonneg_right (mass_le h i) (div_nonneg hn hp.le))
end Static
end DynCore
end
end
section
open DynStochMatching.Reward DynStochMatching.Reward.LP
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Static
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n : ℕ} {D : Instance n} {x : Flow n}
lemma part_mass (h : qbFeasible D x) (i j : Fin n) :
    x.edge i j ≤ passiveRate x j * ∑ l : Fin n,
       if l.val < (support x i).length ∧ j ∈ compatibility x i l.val then
          aRate D x (i,l) / decompositionDenominator D x i l.val else 0 := by
  let f := fun l : ℕ =>
    if l < (support x i).length ∧ j ∈ compatibility x i l then
      labelRate D x i (.active l)/decompositionDenominator D x i l else 0
  change _ ≤ passiveRate x j * ∑ l : Fin n, f l.val
  have eq : ∑ l ∈ Finset.range (support x i).length, f l = ∑ l ∈ Finset.range n, f l := by
    apply Finset.sum_subset (Finset.range_mono (sup_len x i))
    intro l _ hl
    simp [f,show ¬ l < (support x i).length from fun he => hl (Finset.mem_range.mpr he)]
  rw [Fin.sum_univ_eq_sum_range f,←eq,Finset.mul_sum,←recover h i j]
  refine Finset.sum_le_sum fun l hl => ?_
  have ht := Finset.mem_range.mp hl
  by_cases he : j ∈ compatibility x i l
  · simp only [he,if_true,f,ht,and_self]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (active_ge h i l ht) (den_pos h ht).le) (pass_nn h j)
  simp [he,f]
lemma full_mass (h : qbFeasible D x) (j : Fin n) (B : Finset (Fin n)) :
    (∑ i ∈ B, x.edge i j) ≤ passiveRate x j *
      ∑ a ∈ candidates x j B, aRate D x a / decompositionDenominator D x a.1 a.2.val := by
  rw [candidates,Finset.sum_filter,Fintype.sum_prod_type]
  have he (i : Fin n) :
      (∑ l : Fin n, if i ∈ B ∧ l.val < (support x i).length ∧ j ∈ compatibility x i l.val then
        aRate D x (i,l) / decompositionDenominator D x i l.val else 0) =
      if i ∈ B then ∑ l : Fin n, if l.val < (support x i).length ∧ j ∈ compatibility x i l.val then
          aRate D x (i,l) / decompositionDenominator D x i l.val else 0 else 0 := by
    by_cases hi : i ∈ B <;> simp [hi]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => part_mass h i j
theorem quality (h : Selected D x) : Quality D x :=
  ⟨h.qb.1,pass_ge h.qb,h.pos,fun _ _ e => death_pos h.qb e,label_pass h.qb,full_mass h.qb⟩
end Static
theorem guarantee {n : ℕ} (O : LinearOracle) (D : Instance n) (h : sourceDomain D) :
    Guarantee D (chosenFlow O D) := by
  have s := Static.select O D h
  exact ⟨Static.quality s,s.gen,s.bip,s.asym⟩
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}
@[simp] lemma deg_zero : deg (0 : Batch n) = 0 := by ext;simp [deg]
@[simp] lemma earn_zero (D : Instance n) : earn D 0=0 := by simp [earn]
lemma deg_add (b c : Batch n) : deg (b+c) = deg b+deg c := by
  ext i;simp [deg,Finset.sum_add_distrib];ring
lemma earn_add (D : Instance n) (b c : Batch n) : earn D (b+c)=earn D b+earn D c := by
  simp [earn,mul_add,Finset.sum_add_distrib]
lemma nrm (D : Instance n) (s : State n) : normal D s ≤ s := by
  intro i;unfold normal;split
  · exact Nat.zero_le _
  · exact le_rfl
@[simp] lemma nrm_zero (D : Instance n) : normal D 0=0 := by ext;simp [normal]
@[simp] lemma nrm_nrm (D : Instance n) (s : State n) : normal D (normal D s) = normal D s := by
  ext i;unfold normal;split <;> rfl
def Cap (H : ℕ) (z : State n) := ∀ i, z i ≤ H
structure Legal (D : Instance n) (H : ℕ) (s : State n) (b : Batch n) (z : State n) : Prop where
  use : deg b + z ≤ s
  cap : Cap H z
  fixed : normal D z=z
lemma zero_legal (D : Instance n) (H : ℕ) (s : State n) : Legal D H s 0 0 :=
  ⟨by intro i;simp,fun i => Nat.zero_le _,nrm_zero D⟩
lemma state_le (h : Legal D H s b z) : z ≤ residual D s b := by
  intro i
  have hu := h.use i
  have ht := congrFun h.fixed i
  simp only [Pi.add_apply] at hu
  simp only [residual,normal,Pi.sub_apply] at ht ⊢
  split_ifs at * <;> omega
lemma bounded (h : Legal D H s b z) : deg b ≤ s := by
  intro i
  exact (Nat.le_add_right (deg b i) (z i)).trans (h.use i)
lemma legal_res (hb : deg b ≤ s) (hc : Cap H s) : Legal D H s b (residual D s b) := by
  have hu := nrm D (s-deg b)
  refine ⟨?_,?_,nrm_nrm _ _⟩
  · intro i;have hi := hu i;have := hb i
    change deg b i + normal D (s-deg b) i ≤ _
    exact (Nat.add_le_add_left hi _).trans (Nat.add_sub_of_le (hb i)).le
  · intro i;exact (hu i).trans ((Nat.sub_le _ _).trans (hc i))
def single (i j : Fin n) : Batch n := fun a b => if a=i ∧ b=j then 1 else 0
lemma single_deg (i j k : Fin n) :
    deg (single i j) k=(if i=k then 1 else 0)+(if j=k then 1 else 0) := by
  by_cases hi : i=k <;> by_cases hj : j=k <;> simp [deg,single,hi,hj,eq_comm,ite_and]
lemma single_earn (D : Instance n) (i j : Fin n) : earn D (single i j)=D.reward i j := by
  simp [earn,single,ite_and]
lemma pop_edge (i : Fin n) (hi : 0 < deg b i) :
    ∃ a d : Fin n, ∃ c : Batch n, b=c+single a d ∧ (a=i ∨ d=i) := by
  have h : ∃ a d, 0 < b a d ∧ (a=i ∨ d=i) := by
    by_contra hn
    have he (a d : Fin n) (h : a=i ∨ d=i) : b a d ≤ 0 := le_of_not_gt fun hp => hn ⟨a,d,hp,h⟩
    have h1 (j) : b i j=0 := Nat.eq_zero_of_le_zero (he i j (Or.inl rfl))
    have h2 (j) : b j i=0 := Nat.eq_zero_of_le_zero (he j i (Or.inr rfl))
    simp [deg,h1,h2] at hi
  obtain ⟨a,d,hp,ht⟩ := h
  refine ⟨a,d,b-single a d,?_,ht⟩
  ext u v
  simp only [Pi.add_apply,Pi.sub_apply,single]
  split
  · rename_i h;obtain ⟨rfl,rfl⟩ := h;omega
  omega
lemma inc_le (s : State n) (i : Fin n) : s ≤ incr s i := by
  intro j;simp only [incr,Function.update_apply];split <;> subst_vars <;> omega
lemma pop (i : Fin n) (h : Legal D H (incr s i) b z) :
    (Legal D H s b z) ∨
    (∃ v, Legal D H s b v ∧ z=incr v i) ∨
    (∃ a d c, Legal D H s c z ∧ b=c+single a d) := by
  by_cases he : deg b i+z i ≤ s i
  · left
    refine ⟨fun j => ?_,h.cap,h.fixed⟩
    by_cases hj : j=i
    · subst j;exact he
    simpa [incr,hj] using h.use j
  right
  have hi : deg b i+z i ≤ s i+1 := by simpa [incr] using h.use i
  by_cases hz : 0 < z i
  · left
    refine ⟨decr z i,⟨fun j => ?_,fun j => ?_,?_⟩,?_⟩
    · by_cases hj : j=i
      · subst j;simp [decr];omega
      simpa [decr,incr,hj] using h.use j
    · by_cases hj : j=i
      · subst j;simp [decr];have := h.cap i;omega
      simpa [decr,hj] using h.cap j
    · ext j
      have hf := congrFun h.fixed j
      by_cases hj : j=i
      · subst j;simp only [normal,decr,Function.update_self] at *
        split_ifs at * <;> omega
      simpa [normal,decr,hj] using hf
    · ext j
      by_cases hj : j=i
      · subst j;simp [decr,incr];omega
      simp [decr,incr,hj]
  right
  obtain ⟨a,d,c,rfl,ht⟩ := pop_edge (b:=b) i (by omega)
  refine ⟨a,d,c,⟨fun j => ?_,h.cap,h.fixed⟩,rfl⟩
  have hj := h.use j
  simp only [deg_add,Pi.add_apply,single_deg,incr,Function.update_apply] at hj
  simp only [Pi.add_apply]
  by_cases he : j=i
  · subst j;rcases ht with rfl|rfl <;> simp at hj <;> omega
  rw [if_neg he] at hj
  omega
def popn (s : State n) : ℕ := ∑ i, s i
lemma popn_inc (s : State n) (i : Fin n) : popn (incr s i)=popn s+1 := by
  have h (j) : incr s i j=s j+if j=i then 1 else 0 := by
    simp only [incr, Function.update_apply];split <;> subst_vars <;> simp
  simp [popn,h,Finset.sum_add_distrib]
lemma can_dec (h : s ≠ 0) : ∃ i, incr (decr s i) i = s := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨i,?_⟩
  ext j
  by_cases e : j=i
  · subst j;simp [incr,decr];simp at hi;omega
  simp [incr,decr,e]
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}
variable {V U : State n → ℝ}
def Lip (R : ℝ) (V : State n → ℝ) : Prop :=
  ∀ s i, V s ≤ V (incr s i) ∧ V (incr s i) ≤ V s + R
lemma Lip.mono (h : Lip R V) : Monotone V := by
  intro a b hab
  induction b using WellFounded.induction (measure (popn (n:=n))).wf generalizing a with
  | h b ih =>
    by_cases he : a=b
    · exact (congrArg V he).le
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hii : a i < b i := lt_of_le_of_ne (hab i) hi
    have ht : a ≤ decr b i := by
      intro j
      have := hab j
      by_cases hji : j=i
      · subst j;simp [decr];omega
      simpa [decr,hji]
    have hb : incr (decr b i) i=b := by
      ext j
      by_cases hji : j=i
      · subst j;simp [decr,incr];have := hab i;omega
      simp [decr,incr,hji]
    have p := popn_inc (decr b i) i
    rw [hb] at p
    have t := (h (decr b i) i).1
    rw [hb] at t
    exact (ih _ (show popn (decr b i)<popn b by omega) ht).trans t
lemma Lip.bound (h : Lip R V) (s : State n) : V s ≤ V 0 + popn s * R := by
  induction s using WellFounded.induction (measure (popn (n:=n))).wf with
  | h s ih =>
    by_cases he : s=0
    · simp [he,popn]
    obtain ⟨i,hi⟩ := can_dec he
    have p := popn_inc (decr s i) i
    rw [hi] at p
    have t := (h (decr s i) i).2
    rw [hi] at t
    have h1 := ih _ (show popn (decr s i)<popn s by omega)
    rw [p];push_cast;linarith
def mu (D : Instance n) (i : Fin n) := finiteDeathRate (D.lifetime i)
lemma mu_nn (D : Instance n) (i : Fin n) : 0 ≤ mu D i := by
  unfold mu;cases D.lifetime i with
  | immediate => exact le_rfl
  | exponential _ h => exact h.le
def intensity (D : Instance n) (H : ℕ) := ∑ i, (D.arrivalRate i+mu D i*H)
lemma intensity_nn (D : Instance n) (H : ℕ) : 0 ≤ intensity D H :=
  Finset.sum_nonneg fun i _ => add_nonneg (D.positive i).le (mul_nonneg (mu_nn _ _) (by positivity))
def deathStep (H : ℕ) (V : State n → ℝ) (s : State n) (i : Fin n) :=
  s i * V (decr s i) + ((H:ℝ)-s i)*V s
def block (D : Instance n) (H : ℕ) (V : State n → ℝ) (s : State n) (i : Fin n) :=
  D.arrivalRate i * V (incr s i) + mu D i * deathStep H V s i
def J (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :=
  (∑ i, block D H V s i)/(intensity D H+β)
lemma j_eq (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :
    J D H β V s=(intensity D H*V s+gen D V s)/(intensity D H+β) := by
  unfold J gen
  congr 1
  simp only [intensity, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold block deathStep mu;ring
lemma j_mono (D : Instance n) (hb : 0 < β) (hc : Cap H s) (h : V ≤ U) :
    J D H β V s ≤ J D H β U s := by
  apply div_le_div_of_nonneg_right _ (add_nonneg (intensity_nn _ _) hb.le)
  refine Finset.sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_left (h _) (D.positive _).le)
    (mul_le_mul_of_nonneg_left ?_ (mu_nn _ _))
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (by exact_mod_cast hc i)))
lemma shifted (h : Lip R V) (i k : Fin n) (s : State n) :
    V (incr s i) ≤ V (incr (incr s k) i) ∧ V (incr (incr s k) i) ≤ V (incr s i)+R := by
  have he : incr (incr s k) i = incr (incr s i) k := by
    ext j
    simp only [incr,Function.update_apply]
    split_ifs <;> subst_vars <;> simp_all
  rw [he];exact h _ _
lemma shift_death (h : Lip R V) (hr : 0 ≤ R) (k i : Fin n) (hc : Cap H (incr s k)) :
    deathStep H V s i ≤ deathStep H V (incr s k) i ∧
    deathStep H V (incr s k) i ≤ deathStep H V s i + H*R := by
  have hd : V (decr s i) ≤ V (decr (incr s k) i) ∧
      V (decr (incr s k) i) ≤ V (decr s i)+R := by
    by_cases e : i=k ∧ s k=0
    · obtain ⟨rfl,hz⟩ := e
      have he : decr s i = decr (incr s i) i := by
        ext j;by_cases hj : j=i <;> simp [incr,decr,hj,hz]
      rw [he];exact ⟨le_rfl,le_add_of_nonneg_right hr⟩
    have he : decr (incr s k) i = incr (decr s i) k := by
      ext j;simp only [decr,incr,Function.update_apply]
      split_ifs <;> subst_vars <;> omega
    rw [he];exact h _ _
  obtain ⟨h1,h2⟩ := h s k
  have hc' : ((incr s k i):ℝ) ≤ H := by exact_mod_cast hc i
  have hd1 := mul_le_mul_of_nonneg_left hd.1 (Nat.cast_nonneg (α:=ℝ) (s i))
  have hd2 := mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (α:=ℝ) (s i))
  have hs1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc')
  have hs2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc')
  unfold deathStep
  by_cases he : i=k
  · subst i
    have he : decr (incr s k) k=s := by ext j;by_cases hj : j=k <;> simp [incr,decr,hj]
    rw [he] at hd1 hd2 ⊢
    have e : ((incr s k k):ℝ)=s k+1 := by simp [incr]
    rw [e] at hs1 hs2 ⊢
    constructor <;> linarith
  · have e : incr s k i=s i := by simp [incr,he]
    rw [e] at hs1 hs2 ⊢
    constructor <;> linarith
lemma j_lip (D : Instance n) (hb : 0 < β) (hr : 0 ≤ R) (h : Lip R V) (k : Fin n) (hc : Cap H (incr s k)) :
    J D H β V s ≤ J D H β V (incr s k) ∧ J D H β V (incr s k) ≤ J D H β V s+R := by
  have pos := add_pos_of_nonneg_of_pos (intensity_nn D H) hb
  constructor
  · apply div_le_div_of_nonneg_right _ pos.le
    exact Finset.sum_le_sum fun i _ => add_le_add
      (mul_le_mul_of_nonneg_left (shifted h i k s).1 (D.positive _).le)
      (mul_le_mul_of_nonneg_left (shift_death h hr k i hc).1 (mu_nn _ _))
  unfold J
  rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  apply le_trans _ (add_le_add le_rfl (show R*intensity D H ≤ R*(intensity D H+β) by
    gcongr;linarith))
  rw [intensity,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold block
  linarith [mul_le_mul_of_nonneg_left (shifted h i k s).2 (D.positive i).le,
    mul_le_mul_of_nonneg_left (shift_death h hr k i hc).2 (mu_nn D i)]
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}
variable {V U : State n → ℝ}
lemma legal_fin (D : Instance n) (H : ℕ) (s : State n) :
    {p : Batch n × State n | Legal D H s p.1 p.2}.Finite := by
  apply (Set.finite_Iic ((fun i _ => s i : Batch n),s)).subset
  rintro ⟨b,z⟩ (h : Legal D H s b z)
  have hu := h.use
  refine ⟨fun i j => ?_,fun i => ?_⟩
  · have he : b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact he.trans ((Nat.le_add_right _ _).trans (bounded h i))
  · exact (Nat.le_add_left _ _).trans (hu i)
lemma maximize (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :
    ∃ t, (∃ b z, Legal D H s b z ∧ earn D b + J D H β V z=t) ∧
    ∀ b z, Legal D H s b z → earn D b+J D H β V z ≤ t := by
  obtain ⟨⟨b,z⟩,h,ht⟩ := Set.exists_max_image _
    (fun p : Batch n × State n => earn D p.1+J D H β V p.2) (legal_fin D H s) ⟨(0,0),zero_legal D H s⟩
  exact ⟨_,⟨b,z,h,rfl⟩,fun c u hcu => ht (c,u) hcu⟩
def best (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :=
  (maximize D H β V s).choose
lemma attains (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) (s : State n) :
    ∃ b z, Legal D H s b z ∧ earn D b + J D H β V z=best D H β V s :=
  (maximize D H β V s).choose_spec.1
lemma compete (β : ℝ) (V : State n → ℝ) (h : Legal D H s b z) :
    earn D b+J D H β V z ≤ best D H β V s :=
  (maximize D H β V s).choose_spec.2 b z h
lemma best_mono (D : Instance n) (H : ℕ) (hb : 0 < β) (h : V ≤ U) :
    best D H β V ≤ best D H β U := by
  intro s
  obtain ⟨b,z,hz,e⟩ := attains D H β V s
  rw [←e]
  exact le_trans (add_le_add le_rfl (j_mono D hb hz.cap h)) (compete β U hz)
lemma best_lip (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (H : ℕ)
    (hb : 0 < β) (h : Lip R V) : Lip R (best D H β V) := by
  intro s i
  constructor
  · obtain ⟨b,z,hz,e⟩ := attains D H β V s
    rw [←e];exact compete β V ⟨hz.use.trans (inc_le s i),hz.cap,hz.fixed⟩
  obtain ⟨b,z,hz,e⟩ := attains D H β V (incr s i)
  rw [←e]
  rcases pop i hz with hu|⟨v,hv,rfl⟩|⟨a,d,c,hc,rfl⟩
  · exact le_trans (compete β V hu) (le_add_of_nonneg_right hr)
  · linarith [(j_lip D hb hr h i hz.cap).2,compete β V hv]
  · rw [earn_add,single_earn];linarith [hR a d,compete β V hc]
lemma at_zero (D : Instance n) (H : ℕ) (β : ℝ) (V : State n → ℝ) :
    best D H β V 0 = J D H β V 0 := by
  obtain ⟨b,z,h,e⟩ := attains D H β V 0
  have hb : b=0 := by
    ext i j
    have hu := bounded h i
    have he : b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact Nat.eq_zero_of_le_zero (he.trans ((Nat.le_add_right _ _).trans hu))
  have hz : z=0 := by
    ext i
    exact Nat.eq_zero_of_le_zero ((Nat.le_add_left _ _).trans (h.use i))
  simpa [hb,hz] using e.symm
def income (D : Instance n) (R : ℝ) := ∑ i, D.arrivalRate i * R
structure Sub (D : Instance n) (H : ℕ) (β R : ℝ) (V : State n → ℝ) : Prop where
  lip : Lip R V
  low : V ≤ best D H β V
lemma sub_zero (D : Instance n) (H : ℕ) (β : ℝ) (hr : 0 ≤ R) : Sub D H β R 0 := by
  refine ⟨fun s i => ⟨le_rfl,le_add_of_nonneg_right hr⟩,fun s => ?_⟩
  simpa [J,block,deathStep] using compete β (0 : State n → ℝ) (zero_legal D H s)
lemma Sub.upper (h : Sub D H β R V) (hb : 0 < β) : β*V 0 ≤ income D R := by
  have ht := h.low 0
  rw [at_zero,j_eq,le_div_iff₀ (add_pos_of_nonneg_of_pos (intensity_nn _ _) hb)] at ht
  have he : gen D V 0 ≤ income D R := by
    simp only [gen,Pi.zero_apply,Nat.cast_zero,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [(h.lip 0 i).2]) (D.positive i).le
  linarith
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}
variable {V U : State n → ℝ}
abbrev Values (D : Instance n) (H : ℕ) (β R : ℝ) := {V : State n → ℝ // Sub D H β R V}
def val (D : Instance n) (H : ℕ) (β R : ℝ) (s : State n) :=
  ⨆ V : Values D H β R, V.val s
lemma below (hb : 0 < β) (h : Sub D H β R V) : V ≤ val D H β R := by
  intro s
  refine le_ciSup (f:=fun W : Values D H β R => W.val s) ?_ ⟨V,h⟩
  refine ⟨income D R / β + popn s * R,?_⟩
  rintro _ ⟨W,rfl⟩
  exact (W.property.lip.bound s).trans (add_le_add
    ((le_div_iff₀ hb).mpr (by rw [mul_comm];exact W.property.upper hb)) le_rfl)
lemma val_sub (hr : 0 ≤ R) (D : Instance n) (H : ℕ) (hb : 0 < β) :
    Sub D H β R (val D H β R) := by
  letI : Nonempty (Values D H β R) := ⟨⟨_,sub_zero D H β hr⟩⟩
  constructor
  · intro s i
    constructor
    · apply ciSup_le
      exact fun W => ((W.property.lip s i).1).trans (below hb W.property _)
    apply ciSup_le
    exact fun W => ((W.property.lip s i).2).trans (add_le_add (below hb W.property s) le_rfl)
  intro s
  apply ciSup_le
  exact fun W => (W.property.low s).trans (best_mono D H hb (below hb W.property) s)
lemma fixed (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (H : ℕ) (hb : 0 < β) :
    val D H β R = best D H β (val D H β R) := by
  have sub := val_sub hr D H hb
  exact le_antisymm sub.low (below hb ⟨best_lip hr hR H hb sub.lip,best_mono D H hb sub.low⟩)
lemma j_increase (D : Instance n) (hb : 0 < β) (hr : 0 ≤ R) (h : Lip R V)
    (hc : Cap H z) (hle : s ≤ z) : J D H β V s ≤ J D H β V z := by
  induction z using WellFounded.induction (measure (popn (n:=n))).wf with
  | h z ih =>
    by_cases e : s=z
    · rw [e]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    have hii : s i < z i := lt_of_le_of_ne (hle i) hi
    have he : incr (decr z i) i=z := by
      ext j;by_cases hj : j=i
      · subst j;simp [decr,incr];omega
      simp [incr,decr,hj]
    have hs : s ≤ decr z i := by
      intro j
      by_cases hj : j=i
      · subst j;simp [decr];omega
      simpa [decr,hj] using hle j
    have ht := popn_inc (decr z i) i
    rw [he] at ht
    have hc' : Cap H (incr (decr z i) i) := he.symm ▸ hc
    have hi' := (j_lip D hb hr h i hc').1
    rw [he] at hi'
    have hd := (inc_le (decr z i) i).trans he.le
    exact (ih _ (show popn (decr z i)<popn z by omega) (fun j => (hd j).trans (hc j)) hs).trans hi'
lemma legal_comp (h : deg b ≤ s) (k : Legal D H (residual D s b) c z) :
    Legal D H s (b+c) z := by
  refine ⟨fun i => ?_,k.cap,k.fixed⟩
  have ht : deg c i + z i ≤ s i - deg b i := (k.use i).trans (nrm D (s-deg b) i)
  have hb : deg b i ≤ s i := h i
  rw [Pi.add_apply,deg_add,Pi.add_apply];change deg b i + deg c i + z i ≤ s i;omega
lemma optimal_act (e : V = best D H β V) (h : deg b ≤ s) :
    earn D b + V (residual D s b) ≤ V s := by
  obtain ⟨c,z,k,t⟩ := attains D H β V (residual D s b)
  have h1 := compete β V (legal_comp h k)
  rw [earn_add,add_assoc,t,←e] at h1
  exact h1
lemma optimal_wait (e : V = best D H β V) (hs : normal D s=s) (hc : Cap H s) :
    J D H β V s ≤ V s := by
  have h := compete β V (show Legal D H s 0 s from ⟨by simp,hc,hs⟩)
  rwa [earn_zero,zero_add,←e] at h
lemma optimal_rule (e : V = best D H β V) (hb : 0 < β) (hr : 0 ≤ R) (h : Lip R V)
    (hc : Cap H s) :
    ∃ b, deg b ≤ s ∧ earn D b + V (residual D s b) = V s ∧
      J D H β V (residual D s b) = V (residual D s b) := by
  obtain ⟨b,z,k,t⟩ := attains D H β V s
  have ht := legal_res (D:=D) (bounded k) hc
  have h1 := j_increase D hb hr h ht.cap (state_le k)
  have h2 := optimal_act e (bounded k)
  have h3 := optimal_wait e ht.fixed ht.cap
  have e' : best D H β V s=V s := (congrFun e s).symm
  refine ⟨b,bounded k,?_,?_⟩ <;> linarith
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}
def rate (H : ℕ) : ℝ := 1/((H:ℝ)+1)
lemma rate_pos (H : ℕ) : 0 < rate H := by unfold rate;positivity
def normV (D : Instance n) (R : ℝ) (H : ℕ) (s : State n) :=
  val D H (rate H) R s-val D H (rate H) R 0
lemma norm_zero (D : Instance n) (R : ℝ) (H : ℕ) : normV D R H 0=0 := by simp [normV]
lemma norm_lip (D : Instance n) (hr : 0 ≤ R) (H : ℕ) : Lip R (normV D R H) := by
  intro u i;unfold normV
  obtain ⟨a,b⟩ := (val_sub hr D H (rate_pos H)).lip u i
  constructor <;> linarith
lemma norm_sub (D : Instance n) (H : ℕ) (R : ℝ) (s : State n) :
    gen D (normV D R H) s = gen D (val D H (rate H) R) s := by
  simp only [gen,normV,sub_sub_sub_cancel_right]
lemma offset (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (H : ℕ) :
    gen D (normV D R H) 0=rate H * val D H (rate H) R 0 := by
  have h := congrFun (fixed hr hR H (rate_pos H)) 0
  rw [at_zero,j_eq,eq_div_iff (add_pos_of_nonneg_of_pos (intensity_nn _ _) (rate_pos _)).ne'] at h
  rw [norm_sub];linarith
lemma norm_act (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (H : ℕ) (hs : deg b ≤ s) :
    earn D b+normV D R H (residual D s b) ≤ normV D R H s := by
  unfold normV
  linarith [optimal_act (fixed hr hR H (rate_pos H)) hs]
lemma norm_wait (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (hs : normal D s=s) (hc : Cap H s) :
    gen D (normV D R H) s ≤ gen D (normV D R H) 0 + rate H * normV D R H s := by
  have h := optimal_wait (fixed hr hR H (rate_pos H)) hs hc
  rw [j_eq,div_le_iff₀ (add_pos_of_nonneg_of_pos (intensity_nn _ _) (rate_pos _))] at h
  rw [offset hr hR,norm_sub,normV];linarith
lemma norm_rule (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (hc : Cap H s) :
    ∃ b, deg b ≤ s ∧ earn D b+normV D R H (residual D s b)=normV D R H s ∧
    gen D (normV D R H) (residual D s b) =
      gen D (normV D R H) 0 + rate H * normV D R H (residual D s b) := by
  obtain ⟨b,hb,e,he⟩ := optimal_rule (fixed hr hR H (rate_pos H)) (rate_pos H) hr
    (val_sub hr D H (rate_pos H)).lip hc
  refine ⟨b,hb,?_,?_⟩
  · unfold normV;linarith
  rw [j_eq,div_eq_iff (add_pos_of_nonneg_of_pos (intensity_nn _ _) (rate_pos _)).ne'] at he
  rw [offset hr hR,norm_sub,normV];linarith
lemma cluster (D : Instance n) (hr : 0 ≤ R) :
    ∃ V : State n → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ s, Tendsto (fun k => normV D R (φ k) s) atTop (𝓝 (V s)) := by
  have h : ∀ H, normV D R H ∈ Set.Icc (0 : State n → ℝ) (fun s => (popn s:ℝ)*R) := by
    intro H
    have ht := norm_lip D hr H
    constructor
    · intro s
      have h0 : (0 : State n) ≤ s := fun i => Nat.zero_le _
      simpa [norm_zero] using ht.mono h0
    · intro s
      simpa [norm_zero] using ht.bound s
  obtain ⟨V,_,φ,hφ,c⟩ := isCompact_Icc.tendsto_subseq h
  exact ⟨V,φ,hφ,tendsto_pi_nhds.mp c⟩
end DP
end DynCore
end
end
section
open DynStochMatching.Reward
open Filter Topology
open scoped Classical
noncomputable section
namespace DynCore
namespace DP
set_option maxHeartbeats 1000000
set_option linter.all false
variable {n H : ℕ} {D : Instance n} {s z u : State n} {b c : Batch n} {R β : ℝ}
lemma feasible_fin (s : State n) : {b : Batch n | deg b ≤ s}.Finite := by
  apply (Set.finite_Iic (fun i _ => s i : Batch n)).subset
  intro b hb i j
  have he : b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact he.trans ((Nat.le_add_right _ _).trans (show deg b i ≤ s i from hb i))
variable {φ : ℕ → ℕ} {V : State n → ℝ}
lemma eventually_cap (h : StrictMono φ) (s : State n) : ∀ᶠ k in atTop, Cap (φ k) s := by
  apply (eventually_ge_atTop (popn s)).mono
  intro k hk i
  exact le_trans (Finset.single_le_sum (f:=s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (hk.trans (h.id_le _))
lemma gen_limit (c : ∀ s, Tendsto (fun k => normV D R (φ k) s) atTop (𝓝 (V s))) (s : State n) :
    Tendsto (fun k => gen D (normV D R (φ k)) s) atTop (𝓝 (gen D V s)) := by
  unfold gen
  apply Tendsto.add
  · exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((c _).sub (c _))
  · exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((c _).sub (c _))
lemma rhs_limit (h : StrictMono φ)
    (c : ∀ s, Tendsto (fun k => normV D R (φ k) s) atTop (𝓝 (V s))) (s : State n) :
    Tendsto (fun k => gen D (normV D R (φ k)) 0 + rate (φ k)*normV D R (φ k) s)
      atTop (𝓝 (gen D V 0)) := by
  have ht : Tendsto (fun k => rate (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp h.tendsto_atTop
  simpa using (gen_limit c 0).add (ht.mul (c s))
lemma limit_rule (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) (h : StrictMono φ)
    (c : ∀ s, Tendsto (fun k => normV D R (φ k) s) atTop (𝓝 (V s))) (s : State n) :
    ∃ b, deg b ≤ s ∧ earn D b+V (residual D s b)=V s ∧ gen D V (residual D s b)=gen D V 0 := by
  have he : ∃ᶠ k in atTop, ∃ b ∈ {b : Batch n | deg b ≤ s},
      earn D b+normV D R (φ k) (residual D s b)=normV D R (φ k) s ∧
      gen D (normV D R (φ k)) (residual D s b) =
        gen D (normV D R (φ k)) 0+rate (φ k)*normV D R (φ k) (residual D s b) :=
    ((eventually_cap h s).mono fun _ hk => norm_rule hr hR hk).frequently
  obtain ⟨b,hb,ht⟩ := (frequently_exists_finite (feasible_fin s)).mp he
  refine ⟨b,hb,?_,?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq (tendsto_const_nhds.add (c _)) (c _)
      (ht.mono fun _ he => he.1)
  exact tendsto_nhds_unique_of_frequently_eq (gen_limit c _) (rhs_limit h c _)
    (ht.mono fun _ he => he.2)
theorem construct (hr : 0 ≤ R) (hR : ∀ i j, D.reward i j ≤ R) : Nonempty (Bellman D) := by
  obtain ⟨V,φ,h,c⟩ := cluster D hr
  choose B legal tight nxt using limit_rule hr hR h c
  refine ⟨⟨gen D V 0,V,R,B,?_,hr,?_,?_,?_,legal,tight,nxt,rfl⟩⟩
  · exact tendsto_nhds_unique_of_frequently_eq (c 0) tendsto_const_nhds
      (Eventually.frequently (Eventually.of_forall (fun _ => norm_zero _ _ _)))
  · intro s i
    exact ⟨le_of_tendsto_of_tendsto' (c _) (c _) (fun k => (norm_lip D hr (φ k) s i).1),
      le_of_tendsto_of_tendsto' (c _) ((c _).add tendsto_const_nhds)
        (fun k => (norm_lip D hr (φ k) s i).2)⟩
  · intro s hs
    exact le_of_tendsto_of_tendsto (gen_limit c s) (rhs_limit h c s)
      ((eventually_cap h s).mono fun k hk => norm_wait hr hR hs hk)
  intro s b hb
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.add (c _)) (c s)
    fun _ => norm_act hr hR _ hb
end DP
theorem bellman {n : ℕ} (D : Instance n) (_ : 0 < n) : Nonempty (Bellman D) := by
  apply DP.construct (R:=∑ i, ∑ j, |D.reward i j|) (by positivity)
  intro i j
  exact (le_abs_self _).trans ((Finset.single_le_sum (f:=fun k => |D.reward i k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun a => ∑ b, |D.reward a b|) (fun _ _ => by positivity) (Finset.mem_univ i)))
end DynCore
end
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
lemma affine_lintegral {r : ℝ} (hr : 0 < r) (a : ℝ)
    {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (a + x / r)) = ENNReal.ofReal r * ∫⁻ t, F t := by
  have he : Measure.map (fun x : ℝ => a + x / r) volume =
      ENNReal.ofReal r • (volume : Measure ℝ) := by
    simp only [div_eq_mul_inv]
    change Measure.map ((fun x : ℝ => a + x) ∘ fun x => x * r⁻¹) volume = _
    rw [←Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_right
      (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr, Measure.map_smul, map_add_left_eq_self]
  rw [←lintegral_map hf (by fun_prop),he,lintegral_smul_measure];rfl
lemma density_meas : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
lemma ae_ne_const (c : ℝ) : ∀ᵐ x ∂unitLaw, x ≠ c := by
  exact (ae_withDensity_iff density_meas).2 <|
    (show ∀ᵐ x : ℝ, x ≠ c by simp [ae_iff]).mono fun _ hx _ => hx
lemma hazard {r : ℝ} (hr : 0 < r) (a : ℝ) {F : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y → F (a+x/r) y = F (a+x/r) x) :
    (∫⁻ x, F (a+x/r) x ∂unitLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ y, (if a < t ∧ t < a+y/r then F t y else 0) ∂unitLaw := by
  have Hm : Measurable (fun q : ℝ × ℝ =>
      if a < q.1 ∧ q.1 < a+q.2/r then F q.1 q.2 else 0) := by
    exact Measurable.ite (by measurability) hf measurable_const
  have hmp := Measurable.lintegral_prod_right (ν:=unitLaw)
    (f:=fun t y => if a < t ∧ t < a+y/r then F t y else 0) Hm
  have hmf : Measurable (fun x => F (a+x/r) x) :=
    hf.comp (show Measurable fun x : ℝ => (a+x/r,x) by fun_prop)
  rw [←affine_lintegral hr a hmp]
  change (∫⁻ x, F (a+x/r) x ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume density_meas hmf]
  apply lintegral_congr_ae
  filter_upwards [(ae_withDensity_iff (μ := volume) density_meas).mp h,
    (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])] with x hx hx0
  simp only [Pi.mul_apply]
  rcases lt_or_gt_of_ne hx0 with hl|hl
  · simp [exponentialPDF_of_neg hl,show ¬a < a+x/r by
       have := div_neg_of_neg_of_pos hl hr;linarith]
  have hx' := hx (by rw [exponentialPDF_of_nonneg hl.le];positivity)
  have he : exponentialPDF 1 x = unitLaw (Set.Ioi x) := by
    rw [exponentialPDF_of_nonneg hl.le, one_mul, one_mul, ←tail hl.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have he' : (∫⁻ y, (if x < y then F (a+x/r) x else 0) ∂unitLaw) =
      F (a+x/r) x * unitLaw (Set.Ioi x) := by
    change (∫⁻ y, (Set.Ioi x).indicator (fun _ => F (a+x/r) x) y ∂unitLaw) = _
    rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const]
  rw [he,mul_comm,←he']
  apply lintegral_congr_ae
  filter_upwards [hx'] with y hy
  simp only [add_lt_add_iff_left,div_lt_div_iff_of_pos_right hr, lt_add_iff_pos_right,
    div_pos hl hr, true_and]
  by_cases e : x < y
  · simp [e,hy e]
  simp [e]
lemma refresh (i : Seed) {g : RandomSeeds → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, g ω ∂seedLaw) = ∫⁻ ω, ∫⁻ x, g (setAt i ω x) ∂unitLaw ∂seedLaw := by
  rw [← (pres_setAt i).lintegral_comp hg]
  exact lintegral_prod _ (hg.comp (measurable_setAt i)).aemeasurable
lemma refreshed (i : Seed) {P : RandomSeeds → Prop} (h : ∀ᵐ ω ∂seedLaw, P ω) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, P (setAt i ω x) :=
  Measure.ae_ae_of_ae_prod ((pres_setAt i).quasiMeasurePreserving.ae h)
lemma compensate (i : Seed) {r : ℝ} (hr : 0 < r)
    {A : RandomSeeds → ℝ} (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      F (A ω+x/r) (setAt i ω y) = F (A ω+x/r) (setAt i ω x)) :
    (∫⁻ ω, F (A ω+ω i/r) ω ∂seedLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ ω, (if A ω < t ∧ t < A ω+ω i/r then F t ω else 0) ∂seedLaw := by
  let f (t : ℝ) (ω : RandomSeeds) :=
    if A ω < t ∧ t < A ω+ω i/r then F t ω else 0
  have mf : Measurable (Function.uncurry f) := by
    exact Measurable.ite (by measurability) hf measurable_const
  have mg : Measurable (fun ω : RandomSeeds => F (A ω+ω i/r) ω) :=
    hf.comp (show Measurable (fun ω : RandomSeeds => (A ω+ω i/r,ω)) by fun_prop)
  have mz : Measurable (fun ω => ∫⁻ t, f t ω) :=
    Measurable.lintegral_prod_right (f:=fun ω t => f t ω) (mf.comp measurable_swap)
  rw [lintegral_lintegral_swap (f:=f) mf.aemeasurable, refresh i mg, refresh i mz,
    ← lintegral_const_mul _ (Measurable.lintegral_prod_right (ν:=unitLaw)
      (f:=fun ω x => ∫⁻ t, f t (setAt i ω x)) (mz.comp (measurable_setAt i)))]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  let g (t y : ℝ) := F t (setAt i ω y)
  have me : Measurable (fun y => setAt i ω y) :=
    (measurable_setAt i).comp (measurable_const.prodMk measurable_id)
  have mg' : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.prodMk (me.comp measurable_snd))
  have mf' : Measurable (Function.uncurry fun y t => f t (setAt i ω y)) :=
    mf.comp (measurable_snd.prodMk (me.comp measurable_fst))
  rw [lintegral_lintegral_swap mf'.aemeasurable]
  simpa only [f,g,e,show ∀ v, setAt i ω v i = v by simp [setAt]]
    using hazard hr (A ω) mg' hω
lemma factor (i : Seed) {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt i ω u) = G ω)
    {P : ℝ → Prop} [DecidablePred P] (hp : MeasurableSet {u | P u}) :
    (∫⁻ ω, (if P (ω i) then G ω else 0) ∂seedLaw) =
      unitLaw {u | P u} * ∫⁻ ω, G ω ∂seedLaw := by
  have mp : MeasurableSet {ω : RandomSeeds | P (ω i)} := hp.preimage (measurable_pi_apply i)
  have mq : Measurable (fun ω : RandomSeeds => if P (ω i) then G ω else 0) := Measurable.ite mp hg measurable_const
  rw [refresh i mq,
    ←lintegral_const_mul _ hg]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  have he : (∫⁻ u, {u | P u}.indicator (fun _ => G ω) u ∂unitLaw) =
      unitLaw {u | P u} * G ω := by
    rw [lintegral_indicator hp,setLIntegral_const,mul_comm]
  rw [←he]
  apply lintegral_congr_ae
  filter_upwards [hω] with u hu
  rw [hu];simp [setAt,Set.indicator]
lemma factor_pair (i j : Seed) (hij : i ≠ j) {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, ∀ᵐ v ∂unitLaw, G (setAt j (setAt i ω u) v) = G ω)
    {P : ℝ → ℝ → Prop} [∀ u v, Decidable (P u v)]
    (hp : MeasurableSet {p : ℝ × ℝ | P p.1 p.2}) :
    (∫⁻ ω, (if P (ω i) (ω j) then G ω else 0) ∂seedLaw) =
      (unitLaw.prod unitLaw) {p : ℝ × ℝ | P p.1 p.2} * ∫⁻ ω, G ω ∂seedLaw := by
  let Q (ω : RandomSeeds) := if P (ω i) (ω j) then G ω else 0
  have mq : Measurable Q := Measurable.ite
    (hp.preimage (show Measurable (fun ω : RandomSeeds => (ω i,ω j)) by fun_prop)) hg measurable_const
  have mp : Measurable (fun ω => ∫⁻ v, Q (setAt j ω v) ∂unitLaw) :=
    Measurable.lintegral_prod_right (f:=fun ω v => Q (setAt j ω v)) (mq.comp (measurable_setAt j))
  rw [refresh j mq,refresh i mp,←lintegral_const_mul _ hg]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  have he : (∫⁻ p, {p : ℝ × ℝ | P p.1 p.2}.indicator (fun _ => G ω) p ∂unitLaw.prod unitLaw) =
      (unitLaw.prod unitLaw) {p : ℝ × ℝ | P p.1 p.2} * G ω := by
    rw [lintegral_indicator hp,setLIntegral_const,mul_comm]
  rw [←he,lintegral_prod _ (Measurable.indicator measurable_const hp).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hω] with u hu
  apply lintegral_congr_ae
  filter_upwards [hu] with v hv
  unfold Q;rw [hv];simp [setAt,Set.indicator,Function.update_of_ne hij]
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds}
abbrev total (D : Instance n) := totalArrivalRate D.toMarkedPoissonData
abbrev arr (D : Instance n) := arrivalTime D.toMarkedPoissonData
abbrev kind (D : Instance n) := arrivalType D.toMarkedPoissonData
abbrev dep (D : Instance n) := departureTime D
abbrev μ (D : Instance n) (i : Fin n) := finiteDeathRate (D.lifetime i)
def beginAt (D : Instance n) (ω : RandomSeeds) (k : ℕ) :=
  ∑ q ∈ Finset.range k, ω (q,0) / total D
def Positive (ω : RandomSeeds) := ∀ i, 0 < ω i
structure Path (D : Instance n) (ω : RandomSeeds) : Prop where
  pos : Positive ω
  birth : ∀ k, 0 < arr D ω k
  strict : StrictMono (arr D ω)
  typ : ∀ k, ∃ i, kind D ω k = some i
  grows : Tendsto (arr D ω) atTop atTop
  dep_arr : ∀ k m, k ≠ m → dep D ω k ≠ arr D ω m
  dep_dep : ∀ k m, k ≠ m → dep D ω k ≠ dep D ω m
lemma total_pos (D : Instance n) (hn : 0 < n) : 0 < total D := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact Finset.sum_pos (fun i _ => D.positive i) Finset.univ_nonempty
lemma arr_eq (D : Instance n) (ω : RandomSeeds) (k : ℕ) :
    arr D ω k = beginAt D ω k + ω (k,0) / total D :=
  Finset.sum_range_succ _ k
lemma arr_pos (D : Instance n) (hn : 0 < n) (hω : Positive ω) (k : ℕ) : 0 < arr D ω k := by
  rw [arr_eq]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ =>
    (div_pos (hω _) (total_pos D hn)).le) (div_pos (hω _) (total_pos D hn))
lemma arr_strict (D : Instance n) (hn : 0 < n) (hω : Positive ω) : StrictMono (arr D ω) := by
  apply strictMono_nat_of_lt_succ;intro k
  rw [arr_eq D ω (k+1)]
  exact lt_add_of_pos_right _ (div_pos (hω _) (total_pos D hn))
lemma kind_some (D : Instance n) (hn : 0 < n) (hω : Positive ω) (k : ℕ) :
    ∃ i, kind D ω k = some i := by
  by_contra! h
  have hn' : kind D ω k = none := by
    cases e : kind D ω k with
    | some i => exact False.elim (h i e)
    | none => rfl
  let i : Fin n := ⟨n-1,by omega⟩
  unfold kind arrivalType categorical at hn'
  rw [List.find?_eq_none] at hn'
  have hi := hn' i (List.mem_finRange i)
  have he : Finset.univ.filter (fun j => j ≤ i) = Finset.univ := by
    ext j;simp [i,Fin.le_def];omega
  simp only [he, ←Finset.sum_div,decide_eq_true_eq] at hi
  change ¬Real.exp (-ω (k,1)) < total D / total D at hi
  rw [div_self (total_pos D hn).ne',Real.exp_lt_one_iff,neg_neg_iff_pos] at hi
  exact hi (hω _)
lemma dep_eq {i : Fin n} {k : ℕ} (h : kind D ω k = some i) :
    dep D ω k = arr D ω k + ω (k,2) / μ D i := by
  unfold dep departureTime
  rw [show arrivalType _ _ _ = some i from h]
  cases e : D.lifetime i <;> simp [arr,μ,e,finiteDeathRate,lifetimeDuration]
lemma dep_ge (D : Instance n) (hω : Positive ω) (k : ℕ) :
    arr D ω k ≤ dep D ω k := by
  unfold dep departureTime
  split
  · rename_i i _
    cases D.lifetime i with
    | immediate => simp [lifetimeDuration,arr]
    | exponential r hr => exact le_add_of_nonneg_right (div_pos (hω _) hr).le
  · simp [arr]
instance vl_meas : MeasurableSpace VertexLabel := ⊤
instance vl_smc : MeasurableSingletonClass VertexLabel := ⟨fun _ => trivial⟩
instance vl_count : Countable VertexLabel := by
  refine Function.Injective.countable (f:=fun l => match l with
    | .isolated => 0 | .passive => 1 | .active k => k+2) ?_
  rintro (_|_|_) (_|_|_) <;> simp
instance opt_meas {α : Type} : MeasurableSpace (Option α) := ⊤
instance opt_smc {α : Type} : MeasurableSingletonClass (Option α) := ⟨fun _ => trivial⟩
@[fun_prop] lemma arr_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => arr D ω k) := by unfold arr arrivalTime;fun_prop
@[fun_prop] lemma begin_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => beginAt D ω k) := by unfold beginAt;fun_prop
@[fun_prop] lemma cat_meas (n : ℕ) (p : Fin n → ℝ) :
    Measurable (categorical n p) := by
  unfold categorical
  induction List.finRange n with
  | nil => exact measurable_const
  | cons i l ih =>
    simp only [List.find?_cons,Bool.decide_eq_true]
    have hb (z : Prop) [Decidable z] (v : Option (Fin n)) :
        (match decide z with | true => some i | false => v) = if z then some i else v := by
      by_cases hz : z <;> simp [hz]
    convert (Measurable.ite (p:=fun u => u < ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), p j)
      (by measurability) (measurable_const (a:=some i)) ih) using 1
    funext u; split <;> simp_all
    infer_instance
@[fun_prop] lemma kind_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => kind D ω k) := by unfold kind arrivalType;fun_prop
@[fun_prop] lemma dep_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => dep D ω k) := by
  let f (p : ℝ × Option (Fin n)) := match p.2 with
    | some i => lifetimeDuration (D.lifetime i) p.1
    | none => (0 : ℝ)
  have mf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_|i)
    · exact measurable_const
    · cases e : D.lifetime i <;>simp [f,e,lifetimeDuration] <;> fun_prop
  exact (arr_meas D k).add (mf.comp ((measurable_pi_apply (k,2)).prodMk (kind_meas D k)))
@[fun_prop] lemma label_meas (D : Instance n) (x : Flow n) (i : Fin n) :
    Measurable (fun p : ℝ × ℝ => labelVertex D x i p.1 p.2) := by
  unfold labelVertex
  refine Measurable.ite (by measurability) measurable_const (Measurable.ite
    (by measurability) measurable_const ?_)
  exact (measurable_of_countable (fun l : Option (Fin (support x i).length) =>
    match l with | some j => VertexLabel.active j.val | none => .isolated)).comp
      ((cat_meas _ _).comp measurable_snd)
@[fun_prop] lemma label_agent_meas (D : Instance n) (x : Flow n) (k : ℕ) :
    Measurable (fun ω => agentLabel D x ω k) := by
  let f (p : (ℝ × ℝ) × Option (Fin n)) := match p.2 with
    | none => VertexLabel.isolated
    | some i => labelVertex D x i p.1.1 p.1.2
  have mf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_|i)
    · exact measurable_const
    exact label_meas D x i
  exact mf.comp (show Measurable (fun ω : RandomSeeds =>
    ((Real.exp (-ω (k,3)),Real.exp (-ω (k,4))), kind D ω k)) by fun_prop)
lemma seed_large : ∀ᵐ ω ∂seedLaw, ∀ m : ℕ, ∃ k : ℕ, (m : ℝ) < ω (k,0) := by
  apply ae_all_iff.mpr;intro m
  rw [ae_iff]
  have hp : unitLaw (Set.Iic m) < 1 := by
    rw [←ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top,ENNReal.toReal_one,
      ← measureReal_def,←cdf_eq_real, cdf_expMeasure_eq (by norm_num), if_pos (Nat.cast_nonneg _)]
    exact sub_lt_self _ (Real.exp_pos _)
  apply le_zero_iff.mp
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
  intro j
  let s := (Finset.range j).image (fun k : ℕ => (k,(0 : ℕ)))
  have h := Measure.infinitePi_pi (fun _ : Seed => unitLaw)
    (s:=s) (t:=fun _ => Set.Iic (m : ℝ)) (fun _ _ => measurableSet_Iic)
  have sc : s.card = j := by simp [s,Finset.card_image_of_injective _ (show Function.Injective
    (fun k : ℕ => (k,(0 : ℕ))) from fun _ _ h => (Prod.mk.inj h).1)]
  rw [Finset.prod_const,sc] at h
  rw [←h]
  apply measure_mono
  intro ω hω i hi
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  exact le_of_not_gt fun hk => hω ⟨k,hk⟩
lemma grows_seed (D : Instance n) (hn : 0 < n) :
    ∀ᵐ ω ∂seedLaw, Tendsto (arr D ω) atTop atTop := by
  filter_upwards [pos_all,seed_large] with ω hw hm
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨m, hmt⟩ := exists_nat_gt (t * total D)
  obtain ⟨k, hkm⟩ := hm m
  filter_upwards [eventually_ge_atTop k] with j hj
  apply le_trans _ ((arr_strict D hn hw).monotone hj)
  rw [arr_eq]
  apply le_add_of_nonneg_of_le
  · exact Finset.sum_nonneg fun _ _ => (div_pos (hw _) (total_pos D hn)).le
  exact (le_div_iff₀ (total_pos D hn)).2 (hmt.trans hkm).le
lemma avoids (i : Seed) (A : RandomSeeds → ℝ) (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω) :
    ∀ᵐ ω ∂seedLaw, ω i ≠ A ω := by
  have hm : MeasurableSet {ω : RandomSeeds | ω i ≠ A ω} :=
    (measurableSet_eq_fun (measurable_pi_apply i) ha).compl
  rw [←(pres_setAt i).map_eq,ae_map_iff (measurable_setAt i).aemeasurable hm,
    Measure.ae_prod_iff_ae_ae (p:=fun z => setAt i z.1 z.2 i ≠ A (setAt i z.1 z.2)) (hm.preimage (measurable_setAt i))]
  simp only [e,show ∀ ω v, setAt i ω v i = v by simp [setAt]]
  exact Eventually.of_forall fun ω => ae_ne_const (A ω)
lemma begin_set (D : Instance n) (ω : RandomSeeds) (k : ℕ) (v : ℝ) :
    beginAt D (setAt (k,0) ω v) k = beginAt D ω k := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [setAt,Function.update_of_ne (show (j,0) ≠ (k,(0:ℕ)) by
    simp [(Finset.mem_range.mp hj).ne])]
lemma arr_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 0 ∨ m < k) : arr D (setAt (k,b) ω v) m = arr D ω m := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  simp [setAt,Function.update_of_ne (show (j,0) ≠ (k,b) by simp;omega)]
lemma kind_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 1 ∨ m ≠ k) : kind D (setAt (k,b) ω v) m = kind D ω m := by
  simp [kind, arrivalType,setAt,Function.update_of_ne (show (m,1) ≠ (k,b) by simp;omega)]
lemma dep_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 0 ∨ m < k) (h' : b ≠ 1 ∨ m ≠ k) (h'' : b ≠ 2 ∨ m ≠ k) :
    dep D (setAt (k,b) ω v) m = dep D ω m := by
  unfold dep departureTime
  rw [show arrivalTime _ _ _ = _ from arr_set (m:=m) (k:=k) (b:=b) D ω v h,
      show arrivalType _ _ _ = _ from kind_set (m:=m) (k:=k) (b:=b) D ω v h']
  simp [setAt,Function.update_of_ne (show (m,2) ≠ (k,b) by simp;omega),arr,kind]
lemma collision_ae (D : Instance n) (k : ℕ) (A : RandomSeeds → ℝ) (ha : Measurable A)
    (e : ∀ ω x, A (setAt (k,2) ω x) = A ω) :
    ∀ᵐ ω ∂seedLaw, ∀ i, kind D ω k = some i → 0 < μ D i → dep D ω k ≠ A ω := by
  apply ae_all_iff.mpr;intro i
  filter_upwards [avoids (k,2) (fun ω => (A ω-arr D ω k)*μ D i) (by fun_prop)
    (by intro ω x; rw [e,arr_set D ω x (Or.inl (by decide))])] with ω h hi hh
  rw [dep_eq hi]
  intro he
  exact h ((div_eq_iff hh.ne').mp (show ω (k,2)/μ D i = A ω-arr D ω k by linarith))
lemma dep_dichotomy {k : ℕ} {i : Fin n} (hi : kind D ω k = some i) :
    dep D ω k = arr D ω k ∨ 0 < μ D i := by
  rw [dep_eq hi];cases e : D.lifetime i <;> simp [μ,e,finiteDeathRate, *]
theorem path_ae (D : Instance n) (hn : 0 < n) : ∀ᵐ ω ∂seedLaw, Path D ω := by
  have ha : ∀ᵐ ω ∂seedLaw, ∀ k m, k ≠ m → dep D ω k ≠ arr D ω m := by
    apply ae_all_iff.mpr;intro k;apply ae_all_iff.mpr;intro m
    filter_upwards [pos_all,collision_ae D k (fun ω => arr D ω m) (arr_meas D m)
      (fun ω x => arr_set D ω x (.inl (by decide)))] with ω hω hs hkm
    obtain ⟨i,hi⟩ := kind_some D hn hω k
    rcases dep_dichotomy hi with h|h
    · rw [h];exact (arr_strict D hn hω).injective.ne hkm
    exact hs i hi h
  have hb : ∀ᵐ ω ∂seedLaw, ∀ k m, k ≠ m → dep D ω k ≠ dep D ω m := by
    apply ae_all_iff.mpr;intro k;apply ae_all_iff.mpr;intro m
    by_cases e : k = m
    · simp [e]
    filter_upwards [pos_all,ha,collision_ae D k (fun ω => dep D ω m) (dep_meas D m)
      (fun ω x => dep_set D ω x (.inl (by decide)) (.inl (by decide)) (.inr (Ne.symm e)))]
      with ω hω hh hs hkm
    obtain ⟨i,hi⟩ := kind_some D hn hω k
    rcases dep_dichotomy hi with h|h
    · rw [h];exact (hh m k (Ne.symm e)).symm
    exact hs i hi h
  filter_upwards [pos_all,grows_seed D hn, ha,hb] with ω hw hg ha' hb'
  exact ⟨hw,arr_pos D hn hw,arr_strict D hn hw,kind_some D hn hw,hg,ha',hb'⟩
lemma compensate_le (i : Seed) {r : ℝ} (hr : 0 < r)
    {A : RandomSeeds → ℝ} (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      F (A ω+x/r) (setAt i ω y) = F (A ω+x/r) (setAt i ω x)) :
    (∫⁻ ω, F (A ω+ω i/r) ω ∂seedLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ ω, (if A ω < t ∧ t ≤ A ω+ω i/r then F t ω else 0) ∂seedLaw := by
  rw [compensate i hr ha e hf h]
  congr 1
  refine lintegral_congr_ae (Eventually.of_forall fun t => lintegral_congr_ae ?_)
  filter_upwards [avoids i (fun ω => (t-A ω)*r) (by fun_prop)
    (fun ω x => by rw [e])] with ω hω
  have hne : t ≠ A ω + ω i/r := fun he =>
    hω ((div_eq_iff hr.ne').mp (by linarith))
  simp only [le_iff_lt_or_eq,or_iff_left hne]
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
variable {n : ℕ}
def actNow (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) :=
  let S := Finset.range (arrivalCutoff D ω t)
  (S ×ˢ S).filter fun e => π e ω = ENNReal.ofReal t
def preNow (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) : State n :=
  fun i => ((availableBefore D π ω t).filterMap (kind D ω)).count i
def postNow (D : Instance n) (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) : State n :=
  fun i => ((Finset.range (arrivalCutoff D ω t)).filter fun k =>
    kind D ω k = some i ∧ t < dep D ω k ∧ unmatchedAt π ω k t).card
def event (D : Instance n) (ω : RandomSeeds) (t : ℝ) : Prop :=
  (∃ k, arr D ω k = t) ∨ ∃ k, dep D ω k = t
def follows (D : Instance n) (π : MatchingPolicy) (B : Bellman D) : Prop :=
  ∀ᵐ ω ∂seedLaw, ∀ t, event D ω t →
    (∑ e ∈ actNow D π ω t, pairReward D ω e) + B.V (postNow D π ω t) = B.V (preNow D π ω t) ∧
      gen D B.V (postNow D π ω t) = B.g
end
end DynCore
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
abbrev Edge := ℕ × ℕ
abbrev Pairs := Finset Edge
abbrev Types (n : ℕ) := ℕ → Option (Fin n)
def free (E : Pairs) (k : ℕ) := ∀ e ∈ E, e.1 ≠ k ∧ e.2 ≠ k
def left (A : Finset ℕ) (E : Pairs) := A.filter (free E)
def counts (K : Types n) (A : Finset ℕ) : State n := fun i => (A.filter (fun k => K k=some i)).card
def valEdge (D : Instance n) (K : Types n) (e : Edge) : ℝ :=
  match K e.1, K e.2 with
  | some i, some j => D.reward i j
  | _, _ => 0
structure Play (D : Instance n) (K : Types n) (A : Finset ℕ) (E : Pairs) (b : Batch n) : Prop where
  valid : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 < e.2
  disj : ∀ e ∈ E, ∀ f ∈ E, sharesAgent e f → e=f
  pay : ∑ e ∈ E, valEdge D K e = earn D b
  rest : counts K (left A E) + deg b = counts K A
variable {K : Types n} {A : Finset ℕ} {E : Pairs} {i j : Fin n} {u v : ℕ}
lemma counts_erase (hu : u ∈ A) (hk : K u=some i) (j : Fin n) :
    counts K (A.erase u) j + (if i=j then 1 else 0) = counts K A j := by
  unfold counts
  rw [Finset.filter_erase]
  by_cases e : i=j
  · subst j;rw [if_pos rfl]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hu,hk⟩)
  rw [if_neg e,add_zero,Finset.erase_eq_of_notMem (by simp [hk,e])]
lemma pick (h : 0 < counts K A i) : ∃ u ∈ A, K u=some i := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp h
  exact ⟨u,Finset.mem_filter.mp hu⟩
lemma pair (K : Types n) (ha : deg (DP.single i j) ≤ counts K A) :
    ∃ u v, u ∈ A ∧ v ∈ A ∧ u<v ∧
    (K u=some i ∧ K v=some j ∨ K u=some j ∧ K v=some i) ∧
    counts K ((A.erase u).erase v)+deg (DP.single i j) = counts K A := by
  have h : 0 < counts K A i := by
    have t : deg (DP.single i j) i ≤ counts K A i := ha i
    rw [DP.single_deg,if_pos rfl] at t;omega
  obtain ⟨u,hu,ku⟩ := pick h
  have h2 : 0 < counts K (A.erase u) j := by
    have t : deg (DP.single i j) j ≤ counts K A j := ha j
    rw [DP.single_deg,if_pos rfl] at t
    have := counts_erase hu ku j;omega
  obtain ⟨v,hv,kv⟩ := pick h2
  have he : counts K ((A.erase u).erase v)+deg (DP.single i j) = counts K A := by
    ext k
    rw [Pi.add_apply,DP.single_deg]
    have := counts_erase hu ku k
    have := counts_erase hv kv k
    omega
  obtain ⟨hne,hva⟩ := Finset.mem_erase.mp hv
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨v,u,hva,hu,hlt,Or.inr ⟨kv,ku⟩,by rw [Finset.erase_right_comm];exact he⟩
  exact ⟨u,v,hu,hva,hlt,Or.inl ⟨ku,kv⟩,he⟩
lemma extend {c : Batch n} (hu : u ∈ A) (hv : v ∈ A) (hlt : u<v)
    (hk : K u=some i ∧ K v=some j ∨ K u=some j ∧ K v=some i)
    (he : counts K ((A.erase u).erase v)+deg (DP.single i j) = counts K A)
    (h : Play D K ((A.erase u).erase v) E c) :
    Play D K A (insert (u,v) E) (c+DP.single i j) := by
  have hd (e) (hm : e ∈ E) : ¬ sharesAgent (u,v) e := by
    have hh := h.valid e hm
    simp only [Finset.mem_erase] at hh
    simp only [sharesAgent];grind
  have hf : (u,v) ∉ E := fun hh => hd _ hh (Or.inl rfl)
  refine ⟨?_,?_,?_,?_⟩
  · intro e hm
    rcases Finset.mem_insert.mp hm with rfl|h1
    · exact ⟨hu,hv,hlt⟩
    have := h.valid e h1
    simp only [Finset.mem_erase] at this
    exact ⟨this.1.2.2,this.2.1.2.2,this.2.2⟩
  · intro e hm f ht sh
    rcases Finset.mem_insert.mp hm with rfl|h1 <;> rcases Finset.mem_insert.mp ht with rfl|h2
    · rfl
    · exact False.elim (hd _ h2 sh)
    · exact False.elim (hd _ h1 (by unfold sharesAgent at *;grind))
    exact h.disj _ h1 _ h2 sh
  · rw [Finset.sum_insert hf,h.pay,DP.earn_add,DP.single_earn,add_comm]
    rcases hk with ⟨a,d⟩|⟨a,d⟩ <;> simp [valEdge,a,d,D.symmetric i j]
  · have hleft : left A (insert (u,v) E)=left ((A.erase u).erase v) E := by
      ext k;simp [left,free];grind
    rw [hleft,DP.deg_add,←add_assoc,h.rest,he]
lemma realize (D : Instance n) (K : Types n) (A : Finset ℕ) (b : Batch n) (hb : deg b ≤ counts K A) :
    ∃ E, Play D K A E b := by
  induction A using Finset.strongInductionOn generalizing b with
  | _ A ih =>
    by_cases ht : ∃ i, 0 < deg b i
    · obtain ⟨k,hk⟩ := ht
      obtain ⟨i,j,c,rfl,_⟩ := DP.pop_edge k hk
      rw [DP.deg_add] at hb
      obtain ⟨u,v,hu,hv,hlt,hk,he⟩ := pair (i:=i) (j:=j) (A:=A) K
        (fun a => (Nat.le_add_left _ _).trans (hb a))
      have hs : (A.erase u).erase v ⊂ A :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hu)
      rw [←he] at hb
      obtain ⟨E,hE⟩ := ih _ hs c (le_of_add_le_add_right hb)
      exact ⟨_,extend hu hv hlt hk he hE⟩
    have he : b=0 := by
      ext i j
      have hu : b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact Nat.eq_zero_of_le_zero ((hu.trans (Nat.le_add_right _ _)).trans
        (le_of_not_gt (fun hi => ht ⟨i,hi⟩)))
    subst b
    exact ⟨∅,by constructor <;> simp [left,show free ∅ = fun _ => True by ext;simp [free]]⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
def onEdge (f : ℕ → ℕ) (e : Edge) : Edge := (f e.1,f e.2)
variable {K T : Types n} {A : Finset ℕ} {E : Pairs} {f : ℕ → ℕ}
lemma rename_counts (hf : Set.InjOn f A) (he : ∀ i ∈ A, K (f i)=T i) :
    counts K (A.image f)=counts T A := by
  ext i
  have heq : (A.image f).filter (fun k => K k=some i)=(A.filter (fun k => T k=some i)).image f := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,h⟩;exact ⟨j,⟨hj,(he j hj).symm.trans h⟩,rfl⟩
    rintro ⟨j,⟨hj,h⟩,rfl⟩;exact ⟨⟨j,hj,rfl⟩,(he _ hj).trans h⟩
  unfold counts;rw [heq]
  exact Finset.card_image_of_injOn (hf.mono (Finset.filter_subset _ _))
lemma rename_play (h : Play D T A E b) (hf : StrictMonoOn f A)
    (he : ∀ i ∈ A, K (f i)=T i) :
    Play D K (A.image f) (E.image (onEdge f)) b := by
  have hi := hf.injOn
  have ie : Set.InjOn (onEdge f) E := by
    intro e he f' hf' heq
    have a := h.valid _ he
    have b := h.valid _ hf'
    exact Prod.ext (hi a.1 b.1 (congrArg Prod.fst heq)) (hi a.2.1 b.2.1 (congrArg Prod.snd heq))
  have hleft : left (A.image f) (E.image (onEdge f))=(left A E).image f := by
    ext k
    simp only [left,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,hai,rfl⟩,h1⟩
      refine ⟨i,⟨hai,fun e he => ?_⟩,rfl⟩
      obtain ⟨a,b⟩ := h1 (onEdge f e) (Finset.mem_image_of_mem _ he)
      exact ⟨fun h => a (congrArg f h),fun h => b (congrArg f h)⟩
    rintro ⟨i,⟨hai,hi'⟩,rfl⟩
    refine ⟨⟨i,hai,rfl⟩,fun e he => ?_⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨m,n,_⟩ := h.valid _ ha
    exact ⟨fun e => (hi' _ ha).1 (hi m hai e),fun e => (hi' _ ha).2 (hi n hai e)⟩
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨m,n,l⟩ := h.valid _ ha
    exact ⟨Finset.mem_image_of_mem _ m,Finset.mem_image_of_mem _ n,hf m n l⟩
  · intro e he g hg sh
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨p,q,_⟩ := h.valid _ ha
    obtain ⟨r,t,_⟩ := h.valid _ hd
    apply congrArg _ (h.disj a ha d hd ?_)
    rcases sh with e|e|e|e
    · exact Or.inl (hi p r e)
    · exact Or.inr (Or.inl (hi p t e))
    · exact Or.inr (Or.inr (Or.inl (hi q r e)))
    exact Or.inr (Or.inr (Or.inr (hi q t e)))
  · rw [Finset.sum_image ie,←h.pay]
    refine Finset.sum_congr rfl fun e hm => ?_
    obtain ⟨p,q,_⟩ := h.valid _ hm
    simp [valEdge,onEdge,he _ p,he _ q]
  rw [hleft,rename_counts hi he,rename_counts (A:=left A E) (T:=T) (hi.mono (Finset.filter_subset _ _))
    (fun i hi => he i (Finset.mem_filter.mp hi).1),h.rest]
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
def idx (a : List ℕ) (k : ℕ) := a.getD k 0
def size (T : List (Fin n)) : State n := fun i => T.count i
def ref (T : List (Fin n)) : Types n := fun k => T[k]?
lemma by_range (T : List (Fin n)) : counts (ref T) (Finset.range T.length)=size T := by
  ext i
  simp only [counts, size, Finset.card_filter]
  induction T with
  | nil => simp
  | cons a T ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.count_cons]
    simp [ref,beq_iff_eq] at ih ⊢
    exact ih
lemma rule_ex (B : Bellman D) (T : List (Fin n)) :
    ∃ E, Play D (ref T) (Finset.range T.length) E (B.rule (size T)) :=
  realize D _ _ _ (by rw [by_range];apply B.legal)
def rule (B : Bellman D) (T : List (Fin n)) := (rule_ex B T).choose
def play (B : Bellman D) (K : Types n) (a : List ℕ) :=
  (rule B (a.filterMap K)).image (onEdge (idx a))
lemma map_all (K : Types n) (a : List ℕ) (ht : ∀ i, ∃ j, K i=some j) :
    (a.filterMap K).length=a.length ∧ ∀ i < a.length, K (idx a i)=ref (a.filterMap K) i := by
  induction a with
  | nil => simp
  | cons b a ih =>
    obtain ⟨j,hj⟩ := ht b
    rw [List.filterMap_cons,hj]
    refine ⟨by simp [ih.1],fun i hi => ?_⟩
    cases i
    · simpa [idx,ref] using hj
    · simpa [idx,ref,List.getD] using ih.2 _ (Nat.lt_of_succ_lt_succ hi)
lemma idx_eq (a : List ℕ) : (Finset.range a.length).image (idx a) = a.toFinset := by
  ext i
  rw [Finset.mem_image,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hl := Finset.mem_range.mp hk
    exact ⟨k,hl,(List.getD_eq_getElem _ _ hl).symm⟩
  rintro ⟨k,hk,rfl⟩
  exact ⟨k,Finset.mem_range.mpr hk,List.getD_eq_getElem _ _ hk⟩
lemma idx_mono (a : List ℕ) (hs : a.Pairwise (· < ·)) :
    StrictMonoOn (idx a) (Finset.range a.length : Finset ℕ) := by
  intro i hi j hj e
  have hl := Finset.mem_range.mp hi
  have hr := Finset.mem_range.mp hj
  rw [idx,idx,List.getD_eq_getElem _ _ hl,List.getD_eq_getElem _ _ hr]
  exact List.pairwise_iff_getElem.mp hs i j hl hr e
lemma plays (B : Bellman D) (K : Types n) (a : List ℕ)
    (ht : ∀ i, ∃ j, K i=some j) (hs : a.Pairwise (· < ·)) :
    Play D K a.toFinset (play B K a) (B.rule (size (a.filterMap K))) ∧
    counts K a.toFinset = size (a.filterMap K) := by
  obtain ⟨he,h⟩ := map_all K a ht
  have hf : StrictMonoOn (idx a) (Finset.range (a.filterMap K).length : Finset ℕ) := by
    rw [he];exact idx_mono a hs
  have hm (i) (hi : i ∈ Finset.range (a.filterMap K).length) :
      K (idx a i) = ref (a.filterMap K) i := h _ (he ▸ Finset.mem_range.mp hi)
  have hg : (Finset.range (a.filterMap K).length).image (idx a)=a.toFinset := by
    rw [he,idx_eq]
  exact ⟨hg ▸ rename_play (rule_ex B _).choose_spec hf hm,
    by rw [←hg,rename_counts hf.injOn hm,by_range]⟩
lemma plays_iff (B : Bellman D) (K : Types n) (a : List ℕ)
    (ht : ∀ i, ∃ j, K i=some j) (e : Edge) :
    e ∈ play B K a ↔ ∃ u ∈ rule B (a.filterMap K), a[u.1]?=some e.1 ∧ a[u.2]?=some e.2 := by
  rw [play,Finset.mem_image]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  have h := (rule_ex B (a.filterMap K)).choose_spec.valid u hu
  simp only [Finset.mem_range,(map_all K a ht).1] at h
  simp [onEdge,Prod.ext_iff,idx,List.getD,List.getElem?_eq_getElem h.1,List.getElem?_eq_getElem h.2.1]
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
structure Log (n : ℕ) where
  a : ℕ → ℝ≥0∞
  d : ℕ → ℝ≥0∞
  ty : ℕ → Option (Fin n)
def raw (D : Instance n) (ω : RandomSeeds) : Log n :=
  ⟨fun i => ENNReal.ofReal (arr D ω i),fun i => ENNReal.ofReal (dep D ω i),kind D ω⟩
def times (L : Log n) := Set.range L.a ∪ Set.range L.d
def after (L : Log n) (t : ℝ≥0∞) := {r | r ∈ times L ∧ t < r}
def tick (L : Log n) : ℕ → ℝ≥0∞
  | 0 => 0
  | q+1 => sInf (after L (tick L q))
variable {L : Log n} {t r : ℝ≥0∞} {k l : ℕ}
lemma tick_mono (L : Log n) : Monotone (tick L) := by
  apply monotone_nat_of_le_succ
  intro k
  change tick L k ≤ sInf (after L (tick L k))
  exact le_sInf fun _ h => h.2.le
lemma tick_min (h : r ∈ times L) (ht : tick L k < r) : tick L (k+1) ≤ r :=
  sInf_le (show r ∈ after L (tick L k) from ⟨h,ht⟩)
lemma ext_pos (h : Path D ω) (ht : t ∈ times (raw D ω)) : 0 < t ∧ t ≠ ⊤ := by
  rcases ht with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨ENNReal.ofReal_pos.mpr (h.birth i),ENNReal.ofReal_ne_top⟩
  exact ⟨ENNReal.ofReal_pos.mpr ((h.birth i).trans_le (dep_ge D h.pos i)),ENNReal.ofReal_ne_top⟩
lemma bounded_time (h : Path D ω) (ht : t ≠ ⊤) :
    ∃ i, t < (raw D ω).a i ∧
    {u | u ∈ times (raw D ω) ∧ u ≤ (raw D ω).a i}.Finite := by
  obtain ⟨i,hi⟩ := (h.grows.eventually (eventually_gt_atTop t.toReal)).exists
  refine ⟨i,(ENNReal.ofReal_toReal ht) ▸ ?_,?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hi
  let L := raw D ω
  let I := Set.Iic i
  have ha (k : ℕ) (hk : L.a k ≤ L.a i) : k ≤ i :=
    h.strict.le_iff_le.mp ((ENNReal.ofReal_le_ofReal_iff (h.birth i).le).mp hk)
  apply (((Set.finite_Iic i).image L.a).union ((Set.finite_Iic i).image L.d)).subset
  rintro u ⟨(⟨j,rfl⟩|⟨j,rfl⟩),hj⟩
  · exact Or.inl ⟨j,ha j hj,rfl⟩
  exact Or.inr ⟨j,ha j ((ENNReal.ofReal_le_ofReal (dep_ge D h.pos j)).trans hj),rfl⟩
lemma least (h : Path D ω) (ht : t ≠ ⊤) :
    sInf (after (raw D ω) t) ∈ after (raw D ω) t := by
  obtain ⟨i,hi,hf⟩ := bounded_time h ht
  let L := raw D ω
  let S := {u | u ∈ times L ∧ u ≤ L.a i ∧ t < u}
  have fin : S.Finite := hf.subset fun _ hu => ⟨hu.1,hu.2.1⟩
  have ha : L.a i ∈ S := ⟨Or.inl ⟨i,rfl⟩,le_rfl,hi⟩
  obtain ⟨r,hr,hl⟩ := Set.exists_min_image S id fin ⟨_,ha⟩
  have hm : r ∈ after L t := ⟨hr.1,hr.2.2⟩
  suffices sInf (after L t)=r by rw [this];exact hm
  refine le_antisymm (sInf_le hm) (le_sInf ?_)
  intro b hb
  rcases le_total b (L.a i) with e|e
  · exact hl b ⟨hb.1,e,hb.2⟩
  exact hr.2.1.trans e
lemma tick_mem (h : Path D ω) (k : ℕ) :
    tick (raw D ω) (k+1) ∈ after (raw D ω) (tick (raw D ω) k) := by
  induction k with
  | zero => exact least h ENNReal.zero_ne_top
  | succ k ih => exact least h (ext_pos h ih.1).2
lemma tick_strict (h : Path D ω) : StrictMono (tick (raw D ω)) :=
  strictMono_nat_of_lt_succ fun k => (tick_mem h k).2
lemma epoch_eq (h : Path D ω) (k : ℕ) : epoch D ω k=tick (raw D ω) (k+1) := by
  induction k with
  | zero =>
    rw [epoch,tick,tick]
    have he : externalEpochs D ω=after (raw D ω) 0 := Set.ext fun t =>
      ⟨fun h1 => ⟨h1,(ext_pos h h1).1⟩,fun h1 => h1.1⟩
    rw [he]
  | succ k ih => rw [epoch,ih];rfl
lemma cover (h : Path D ω) (ht : t ∈ times (raw D ω)) :
    ∃ k, tick (raw D ω) (k+1)=t := by
  let L := raw D ω
  have hu : ∃ k, t ≤ tick L k := by
    by_contra! hh
    obtain ⟨i,hi,hf⟩ := bounded_time h (ext_pos h ht).2
    have hk : (Set.range (fun k : ℕ => tick L (k+1))).Finite := by
      apply hf.subset
      rintro _ ⟨k,rfl⟩
      exact ⟨(tick_mem h k).1,((hh (k+1)).trans hi).le⟩
    have hs : StrictMono (fun k : ℕ => tick L (k+1)) := fun i j hij => tick_strict h (by omega)
    exact (Set.infinite_range_of_injective hs.injective) hk
  have hb := Nat.find_spec hu
  cases e : Nat.find hu with
  | zero =>
    rw [e] at hb
    exact False.elim ((ext_pos h ht).1.not_ge hb)
  | succ k =>
    rw [e] at hb
    exact ⟨k,le_antisymm (tick_min ht (lt_of_not_ge (Nat.find_min hu (m:=k) (by omega)))) hb⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
variable {L : Log n} {k l : ℕ} {e f : Edge} {t r : ℝ≥0∞} {E : Pairs}
def cutoff (L : Log n) (t : ℝ≥0∞) := if h : ∃ k, t < L.a k then Nat.find h else 0
def alive (L : Log n) (t : ℝ≥0∞) (i : ℕ) :=
  L.a i ≤ t ∧ (t < L.d i ∨ t=L.a i)
def agents (L : Log n) (t : ℝ≥0∞) (E : Pairs) :=
  (List.range (cutoff L t)).filter fun i => alive L t i ∧ free E i
def update (B : Bellman D) (L : Log n) (t : ℝ≥0∞) (E : Pairs) :=
  play B L.ty (agents L t E)
def used (B : Bellman D) (L : Log n) : ℕ → Pairs
  | 0 => ∅
  | k+1 => used B L k ∪ update B L (tick L (k+1)) (used B L k)
def move (B : Bellman D) (L : Log n) (k : ℕ) :=
  update B L (tick L (k+1)) (used B L k)
def time (B : Bellman D) (L : Log n) (e : Edge) := ⨅ k, if e ∈ move B L k then tick L (k+1) else ⊤
def policy (B : Bellman D) : MatchingPolicy := fun e ω => time B (raw D ω) e
variable {B : Bellman D}
lemma step_order (L : Log n) (t : ℝ≥0∞) (E : Pairs) : (agents L t E).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
lemma at_move (h : Path D ω) (k : ℕ) (B : Bellman D) :
    let A := agents (raw D ω) (tick (raw D ω) (k+1)) (used B (raw D ω) k)
    Play D (kind D ω) A.toFinset (move B (raw D ω) k)
      (B.rule (size (A.filterMap (kind D ω)))) ∧
      counts (kind D ω) A.toFinset=size (A.filterMap (kind D ω)) :=
  plays B _ _ h.typ (step_order _ _ _)
lemma earlier :
    e ∈ used B L k ↔ ∃ j < k, e ∈ move B L j := by
  induction k with
  | zero => simp [used]
  | succ k ih =>
    rw [used,Finset.mem_union,ih]
    exact ⟨fun h => h.elim (fun ⟨j,hj,h⟩ => ⟨j,by omega,h⟩) (fun h => ⟨k,by omega,h⟩),
      fun ⟨j,hj,h⟩ => if he : j=k then Or.inr (he ▸ h) else Or.inl ⟨j,by omega,h⟩⟩
lemma mem_agents :
    k ∈ (agents L t E).toFinset ↔ k < cutoff L t ∧ alive L t k ∧ free E k := by
  simp [agents]
lemma disjoint (h : Path D ω) (he : e ∈ move B (raw D ω) k)
    (hf : f ∈ move B (raw D ω) l) (hs : sharesAgent e f) : k=l ∧ e=f := by
  have aux {e f : Edge} {k l : ℕ} (he : e ∈ move B (raw D ω) k)
      (hf : f ∈ move B (raw D ω) l) (hs : sharesAgent e f) : k ≤ l := by
    by_contra! hl
    have hu := earlier.mpr (show ∃ j < k, f ∈ move B (raw D ω) j from ⟨l,hl,hf⟩)
    obtain ⟨a,b,_⟩ := (at_move h k B).1.valid e he
    have ha := (mem_agents.mp a).2.2 f hu
    have hb := (mem_agents.mp b).2.2 f hu
    unfold sharesAgent at hs;grind
  have ht := le_antisymm (aux he hf hs) (aux hf he (by unfold sharesAgent at *;grind))
  subst l
  exact ⟨rfl,(at_move h k B).1.disj e he f hf hs⟩
lemma at_time (h : Path D ω) (he : e ∈ move B (raw D ω) k) :
    policy B e ω = tick (raw D ω) (k+1) := by
  apply le_antisymm
  · exact iInf_le_of_le k (by rw [if_pos he])
  apply le_iInf;intro j
  split
  · rename_i hj
    rw [(disjoint h he hj (Or.inl rfl)).1]
  exact le_top
lemma has_time (he : policy B e ω ≠ ⊤) : ∃ k, e ∈ move B (raw D ω) k := by
  by_contra! hh;exact he (by simp [policy,time,hh])
lemma occurs (h : Path D ω) :
    policy B e ω=tick (raw D ω) (k+1) ↔ e ∈ move B (raw D ω) k := by
  refine ⟨fun he => ?_,at_time h⟩
  obtain ⟨j,hj⟩ := has_time (he ▸ (ext_pos h (tick_mem h k).1).2 : policy B e ω ≠ ⊤)
  have hk := (tick_strict h).injective ((at_time h hj).symm.trans he)
  rwa [Nat.succ.inj hk] at hj
lemma before (h : Path D ω) :
    e ∈ used B (raw D ω) k ↔ policy B e ω < tick (raw D ω) (k+1) := by
  rw [earlier]
  constructor
  · rintro ⟨j,hj,h1⟩
    rw [at_time h h1];exact tick_strict h (by omega)
  intro he
  obtain ⟨j,hj⟩ := has_time (ne_of_lt (lt_of_lt_of_le he le_top))
  rw [at_time h hj] at he
  exact ⟨j,Nat.succ_lt_succ_iff.mp ((tick_strict h).lt_iff_lt.mp he),hj⟩
end Fire
end DynCore
end
end
section
open DynStochMatching.Reward
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace DynCore
namespace Fire
set_option linter.all false
set_option maxHeartbeats 1200000
variable {n : ℕ} {D : Instance n} {ω : RandomSeeds} {s : State n} {b : Batch n}
variable {Ω α β : Type} [MeasurableSpace Ω] {a : Ω → α} {b : Ω → β}
def Disc (f : Ω → α) := ∀ x, MeasurableSet {ω | f ω=x}
lemma Disc.const (x : α) : Disc (fun _ : Ω => x) := by intro y;by_cases e : x=y <;> simp [e]
lemma Disc.test [Countable α] (ha : Disc a) (p : α → Ω → Prop)
    (h : ∀ x, MeasurableSet {ω | p x ω}) : MeasurableSet {ω | p (a ω) ω} := by
  have he : {ω | p (a ω) ω}=⋃ x, {ω | a ω=x} ∩ {ω | p x ω} := by ext;simp
  rw [he];exact MeasurableSet.iUnion fun x => (ha x).inter (h x)
lemma Disc.bind [Countable α] (ha : Disc a) (f : α → Ω → β) (h : ∀ x, Disc (f x)) :
    Disc (fun ω => f (a ω) ω) :=
  fun y => ha.test (fun x ω => f x ω=y) (fun x => h x y)
lemma Disc.map [Countable α] (ha : Disc a) (f : α → β) : Disc (fun ω => f (a ω)) :=
  ha.bind (fun x _ => f x) (fun x => Disc.const _)
lemma disc_if {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    (ha : Disc a) {a' : Ω → α} (hb : Disc a') :
    Disc (fun ω => if p ω then a ω else a' ω) := by
  intro x
  have h : {ω | (if p ω then a ω else a' ω)=x} =
      ({ω | p ω} ∩ {ω | a ω=x}) ∪ ({ω | p ω}ᶜ ∩ {ω | a' ω=x}) := by
    ext ω;by_cases he : p ω <;> simp [he]
  rw [h];exact (hp.inter (ha x)).union (hp.compl.inter (hb x))
structure Seen (f : Ω → Log n) : Prop where
  a : ∀ k, Measurable (fun ω => (f ω).a k)
  d : ∀ k, Measurable (fun ω => (f ω).d k)
  ty : ∀ k, Disc (fun ω => (f ω).ty k)
variable {f : Ω → Log n} {t : Ω → ℝ≥0∞}
def waitTime (t : ℝ≥0∞) (a : ℕ → ℝ≥0∞) := ⨅ k, if t < a k then a k else ⊤
lemma next_eq (L : Log n) (t : ℝ≥0∞) :
    sInf (after L t) = waitTime t L.a ⊓ waitTime t L.d := by
  apply le_antisymm
  · apply le_inf <;> apply le_iInf <;> intro k <;> split
    · rename_i h; exact sInf_le (show L.a k ∈ after L t from ⟨Or.inl ⟨k,rfl⟩,h⟩)
    · exact le_top
    · rename_i h; exact sInf_le (show L.d k ∈ after L t from ⟨Or.inr ⟨k,rfl⟩,h⟩)
    exact le_top
  apply le_sInf
  rintro _ ⟨(⟨k,rfl⟩|⟨k,rfl⟩),hk⟩
  · exact inf_le_of_left_le (iInf_le_of_le k (by rw [if_pos hk]))
  exact inf_le_of_right_le (iInf_le_of_le k (by rw [if_pos hk]))
lemma Seen.ticks (h : Seen f) (k : ℕ) : Measurable (fun ω => tick (f ω) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [tick,next_eq,waitTime]
    exact (Measurable.iInf fun i => Measurable.ite (measurableSet_lt ih (h.a i)) (h.a i) measurable_const).inf
      (Measurable.iInf fun i => Measurable.ite (measurableSet_lt ih (h.d i)) (h.d i) measurable_const)
lemma Seen.cuts (h : Seen f) (ht : Measurable t) : Disc (fun ω => cutoff (f ω) (t ω)) := by
  intro i
  let A := fun k => {ω | t ω < (f ω).a k}
  have hA (k) : MeasurableSet (A k) := measurableSet_lt ht (h.a k)
  have he : {ω | cutoff (f ω) (t ω) = i} =
      (A i ∩ ⋂ k < i, (A k)ᶜ) ∪ ({ω : Ω | 0=i} ∩ ⋂ k, (A k)ᶜ) := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,A,cutoff]
    split
    · rename_i hx
      have hh : ¬ ∀ k, ¬ t ω < (f ω).a k := not_forall.mpr (by simpa using hx)
      simp [Nat.find_eq_iff,hh]
      intro _ hu;obtain ⟨k,hk⟩ := hx;exact False.elim (hk.not_ge (hu k))
    rename_i hx
    push Not at hx
    simp [not_lt_of_ge (hx i),fun k => not_lt_of_ge (hx k)]
  rw [he]
  exact ((hA i).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hA k).compl)).union
    ((Disc.const (0:ℕ) i).inter (MeasurableSet.iInter fun k => (hA k).compl))
lemma Seen.agent (h : Seen f) (ht : Measurable t) (E : Pairs) :
    Disc (fun ω => agents (f ω) (t ω) E) := by
  refine (h.cuts ht).bind (fun k ω => (List.range k).filter fun i =>
    decide (alive (f ω) (t ω) i ∧ free E i)) ?_
  intro k
  generalize List.range k = l
  induction l with
  | nil => exact Disc.const []
  | cons i l ih =>
    have h1 : MeasurableSet {ω | alive (f ω) (t ω) i} :=
      (measurableSet_le (h.a i) ht).inter
        ((measurableSet_lt ht (h.d i)).union (measurableSet_eq_fun ht (h.a i)))
    by_cases he : free E i
    · simp only [List.filter_cons,he,and_true,decide_eq_true_eq]
      exact disc_if h1 (ih.map (List.cons i)) ih
    simp only [List.filter_cons,he,and_false,decide_false,Bool.false_eq_true,if_false]
    exact ih
lemma Seen.mapType (h : Seen f) (l : List ℕ) : Disc (fun ω => l.filterMap (f ω).ty) := by
  induction l with
  | nil => exact Disc.const []
  | cons i l ih =>
    simp only [List.filterMap_cons]
    let g := fun (o : Option (Fin n)) (ω : Ω) => match o with
      | none => l.filterMap (f ω).ty
      | some a => a::l.filterMap (f ω).ty
    have hg : ∀ o, Disc (g o) := by
      intro o;cases o with
      | none => exact ih
      | some a => exact ih.map (List.cons a)
    convert (h.ty i).bind g hg using 1
    funext ω;unfold g;cases (f ω).ty i <;> rfl
lemma Seen.up (h : Seen f) (ht : Measurable t) (B : Bellman D) (E : Pairs) :
    Disc (fun ω => update B (f ω) (t ω) E) :=
  (h.agent ht E).bind (fun a ω => play B (f ω).ty a) fun a =>
    (h.mapType a).map (fun types => (rule B types).image (onEdge (idx a)))
lemma Seen.history (h : Seen f) (B : Bellman D) (k : ℕ) : Disc (fun ω => used B (f ω) k) := by
  induction k with
  | zero => exact Disc.const ∅
  | succ k ih =>
    exact ih.bind (fun E ω => E ∪ update B (f ω) (tick (f ω) (k+1)) E)
      (fun E => (h.up (h.ticks _) B E).map (fun a => E ∪ a))
lemma Seen.decides (h : Seen f) (B : Bellman D) (e : Edge) :
    Measurable (fun ω => time B (f ω) e) := by
  apply Measurable.iInf
  intro k
  have hm : Disc (fun ω => move B (f ω) k) := (h.history B k).bind
    (fun E ω => update B (f ω) (tick (f ω) (k+1)) E) (fun E => h.up (h.ticks _) B E)
  apply Measurable.ite _ (h.ticks _) measurable_const
  exact hm.test (fun E _ => e ∈ E) fun E => by by_cases he : e ∈ E <;> simp [he]
end Fire
end DynCore
end
end


