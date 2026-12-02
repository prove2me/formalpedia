-- Prove2me | solution 1 for DirectedPathIPSSourceDegree.exact_degree_and_size
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T08:46:05.72518+00:00
-- url     : https://prove2.me/submissions/6232ea5b-5921-47d5-8a37-02d4c9ef3ca1

import Definitions.hex_b9.hex_27.Def_T69P06DirectedPathDegree
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

-- Source module: PathDegreeUpper
namespace DirectedPathIPSSourceDegree

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- Path nodes are numbered from the fixed left value one at 0 to the
fixed right value zero at n+1; intervening nodes are the n input variables. -/
def pathNode (K : Type*) [Field K] (n t : ℕ) : Circuit K n :=
  if h₀ : t = 0 then .constant 1
  else if ht : t ≤ n then .variable (.input ⟨t - 1, by omega⟩)
  else .constant 0

def Circuit.complement (C : Circuit K n) : Circuit K n :=
  .add (.constant 1) (.mul (.constant (-1)) C)

def pathNodeValue (K : Type*) [Field K] (n t : ℕ) : Poly K n :=
  (pathNode K n t).eval

def unitEdgeVar (t : ℕ) (ht : t ≤ n) : Var n :=
  if h₀ : t = 0 then .source
  else if he : t = n then .sink
  else .edge ⟨t - 1, by omega⟩

def zeroEval (K : Type*) [Field K] (n : ℕ) : Poly K n →+* Poly K n :=
  MvPolynomial.eval₂Hom MvPolynomial.C zeroPlaceholderSubstitution

def pathEval (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) : Poly K n →+* Poly K n :=
  MvPolynomial.eval₂Hom MvPolynomial.C (inputSubstitution hn)

@[simp] theorem pathNode_gates (t : ℕ) : (pathNode K n t).gates = 0 := by
  unfold pathNode
  split
  · rfl
  · split <;> rfl

@[simp] theorem pathNode_depth (t : ℕ) : (pathNode K n t).depth = 0 := by
  unfold pathNode
  split
  · rfl
  · split <;> rfl

@[simp] theorem pathNodeValue_left : pathNodeValue K n 0 = 1 := by
  simp [pathNodeValue, pathNode, Circuit.eval]

@[simp] theorem pathNodeValue_right : pathNodeValue K n (n + 1) = 0 := by
  simp [pathNodeValue, pathNode, Circuit.eval]

@[simp] theorem pathEval_node (hn : 0 < n) (t : ℕ) :
    pathEval K hn (pathNodeValue K n t) = pathNodeValue K n t := by
  unfold pathNodeValue pathNode
  split
  · simp [Circuit.eval]
  · split <;> simp [Circuit.eval, pathEval, MvPolynomial.eval₂Hom_X', inputSubstitution, inputX]

@[simp] theorem complement_eval (C : Circuit K n) : C.complement.eval = 1 - C.eval := by
  simp [Circuit.complement, Circuit.eval, sub_eq_add_neg]

@[simp] theorem pathNodeValue_degree (t : ℕ) : (pathNodeValue K n t).totalDegree ≤ 1 := by
  unfold pathNodeValue pathNode
  split
  · simp [Circuit.eval]
  · split <;> simp [Circuit.eval]

theorem complement_node_degree (t : ℕ) :
    ((pathNode K n t).complement.eval).totalDegree ≤ 1 := by
  rw [complement_eval, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  refine max_le (by simp) ?_
  change (-(pathNodeValue K n t)).totalDegree ≤ 1
  rw [MvPolynomial.totalDegree_neg]
  exact pathNodeValue_degree t

theorem pathEval_unitEdge (hn : 0 < n) (t : ℕ) (ht : t ≤ n) :
    pathEval K hn (MvPolynomial.X (unitEdgeVar t ht)) =
      pathNodeValue K n t * (1 - pathNodeValue K n (t + 1)) := by
  unfold pathEval unitEdgeVar
  rw [MvPolynomial.eval₂Hom_X']
  split
  · rename_i h
    subst t
    simp [inputSubstitution, sourceConstraint, pathNodeValue, pathNode, Circuit.eval,
      inputX, show 1 ≤ n from hn]
  · rename_i h₀
    split
    · rename_i h
      subst t
      simp [inputSubstitution, sinkConstraint, pathNodeValue, pathNode, Circuit.eval,
        inputX, Nat.ne_of_gt hn]
    · rename_i hlast
      have hnext : t + 1 ≤ n := by omega
      simp [inputSubstitution, edgeConstraint, pathNodeValue, pathNode, Circuit.eval,
        inputX, h₀, ht, hnext]
      omega

/-- A certificate for the gap between path nodes i and j. Height measures
the recursive split tree, not the number of edges. -/
structure GapCircuit (K : Type*) [Field K] {n : ℕ} (hn : 0 < n)
    (i j degree height : ℕ) where
  circuit : Circuit K n
  zero : zeroEval K n circuit.eval = 0
  subst : pathEval K hn circuit.eval = pathNodeValue K n i * (1 - pathNodeValue K n j)
  degreeBound : circuit.eval.totalDegree ≤ degree
  gatesLower : j - i - 1 ≤ circuit.gates
  gatesUpper : circuit.gates ≤ 5 * (j - i - 1)
  depthUpper : circuit.depth ≤ 4 * height

def gapLeaf (hn : 0 < n) (t : ℕ) (ht : t ≤ n) : GapCircuit K hn t (t + 1) 1 0 where
  circuit := .variable (unitEdgeVar t ht)
  zero := by
    simp only [Circuit.eval, zeroEval, MvPolynomial.eval₂Hom_X', unitEdgeVar]
    split
    · rfl
    · split <;> rfl
  subst := pathEval_unitEdge hn t ht
  degreeBound := by simp [Circuit.eval]
  gatesLower := by simp [Circuit.gates]
  gatesUpper := by simp [Circuit.gates]
  depthUpper := by simp [Circuit.depth]

def GapCircuit.widen {hn : 0 < n} {i j d h d' h' : ℕ}
    (A : GapCircuit K hn i j d h) (hd : d ≤ d') (hh : h ≤ h') :
    GapCircuit K hn i j d' h' where
  circuit := A.circuit
  zero := A.zero
  subst := A.subst
  degreeBound := A.degreeBound.trans hd
  gatesLower := A.gatesLower
  gatesUpper := A.gatesUpper
  depthUpper := A.depthUpper.trans (Nat.mul_le_mul_left _ hh)

/-- Join two certified intervals at their common endpoint, omitting the
left/right multiplier when the corresponding global endpoint is fixed. -/
def gapJoin {hn : 0 < n} {i m j a b h k d : ℕ}
    (A : GapCircuit K hn i m a h) (B : GapCircuit K hn m j b k)
    (him : i < m) (hmj : m < j)
    (ha : a + (if j = n + 1 then 0 else 1) ≤ d)
    (hb : b + (if i = 0 then 0 else 1) ≤ d) :
    GapCircuit K hn i j d (max h k + 1) := by
  let L := if j = n + 1 then A.circuit else
    Circuit.mul (Circuit.complement (pathNode K n j)) A.circuit
  let R := if i = 0 then B.circuit else Circuit.mul (pathNode K n i) B.circuit
  have hLzero : zeroEval K n L.eval = 0 := by
    by_cases hj : j = n + 1 <;> simp [L, hj, Circuit.eval, A.zero]
  have hRzero : zeroEval K n R.eval = 0 := by
    by_cases hi : i = 0 <;> simp [R, hi, Circuit.eval, B.zero]
  have hLsubst : pathEval K hn L.eval =
      (1 - pathNodeValue K n j) * (pathNodeValue K n i * (1 - pathNodeValue K n m)) := by
    by_cases hj : j = n + 1
    · simp [L, hj, A.subst]
    · simp only [L, if_neg hj, Circuit.eval, complement_eval, map_mul, map_sub,
        map_one, A.subst]
      rw [show (pathNode K n j).eval = pathNodeValue K n j from rfl, pathEval_node]
  have hRsubst : pathEval K hn R.eval =
      pathNodeValue K n i * (pathNodeValue K n m * (1 - pathNodeValue K n j)) := by
    by_cases hi : i = 0
    · simp [R, hi, B.subst]
    · simp only [R, if_neg hi, Circuit.eval, map_mul, B.subst]
      rw [show (pathNode K n i).eval = pathNodeValue K n i from rfl, pathEval_node]
  have hLdeg : L.eval.totalDegree ≤ d := by
    by_cases hj : j = n + 1
    · simpa [L, hj] using A.degreeBound.trans (by simpa [hj] using ha : a ≤ d)
    · simp only [L, if_neg hj, Circuit.eval]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add (complement_node_degree (K := K) (n := n) j)
          A.degreeBound).trans (by simpa [hj, Nat.add_comm] using ha))
  have hRdeg : R.eval.totalDegree ≤ d := by
    by_cases hi : i = 0
    · simpa [R, hi] using B.degreeBound.trans (by simpa [hi] using hb : b ≤ d)
    · simp only [R, if_neg hi, Circuit.eval]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add (pathNodeValue_degree (K := K) (n := n) i)
          B.degreeBound).trans (by simpa [hi, Nat.add_comm] using hb))
  have hLg : A.circuit.gates ≤ L.gates ∧ L.gates ≤ A.circuit.gates + 3 := by
    by_cases hj : j = n + 1 <;>
      simp [L, hj, Circuit.complement, Circuit.gates, pathNode_gates] <;> omega
  have hRg : B.circuit.gates ≤ R.gates ∧ R.gates ≤ B.circuit.gates + 1 := by
    by_cases hi : i = 0 <;> simp [R, hi, Circuit.gates, pathNode_gates] <;> omega
  have hLd : L.depth ≤ 4 * h + 3 := by
    have hh := A.depthUpper
    by_cases hj : j = n + 1
    · simpa [L, hj] using Nat.le_add_right_of_le hh
    · simp [L, hj, Circuit.complement, Circuit.depth, pathNode_depth]
      omega
  have hRd : R.depth ≤ 4 * k + 1 := by
    have hk := B.depthUpper
    by_cases hi : i = 0
    · simpa [R, hi] using Nat.le_add_right_of_le hk
    · simp [R, hi, Circuit.depth, pathNode_depth]
      omega
  refine ⟨.add L R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Circuit.eval, hLzero, hRzero]
  · simp only [Circuit.eval, map_add, hLsubst, hRsubst]
    ring
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le hLdeg hRdeg)
  · simp only [Circuit.gates]
    have hA := A.gatesLower
    have hB := B.gatesLower
    omega
  · simp only [Circuit.gates]
    have hA := A.gatesUpper
    have hB := B.gatesUpper
    omega
  · simp only [Circuit.depth]
    have hmax := max_le_max hLd hRd
    have hle : max (4 * h + 3) (4 * k + 1) ≤ 4 * max h k + 3 := by omega
    omega

end
end DirectedPathIPSSourceDegree

-- Source module: PathCapacity
namespace DirectedPathIPSSourceDegree

noncomputable section

universe u v

variable {K : Type*} [Field K] {n : ℕ}

/-- Degree `h+1` can cover `2^h` unconstrained consecutive edges. -/
def regularGap (hn : 0 < n) (h : ℕ) : ∀ i j, i < j → j ≤ n + 1 →
    j - i ≤ 2 ^ h → GapCircuit K hn i j (h + 1) h := by
  induction h with
  | zero =>
    intro i j hij hj hlen
    have heq : j = i + 1 := by simp at hlen; omega
    subst j
    exact gapLeaf hn i (by omega)
  | succ h ih =>
    intro i j hij hj hlen
    by_cases hshort : j - i ≤ 2 ^ h
    · exact (ih i j hij hj hshort).widen (by omega) (by omega)
    · let mid := i + 2 ^ h
      have hp : 0 < 2 ^ h := Nat.two_pow_pos h
      have him : i < mid := by dsimp [mid]; omega
      have hmj : mid < j := by dsimp [mid]; omega
      have hleft : mid - i ≤ 2 ^ h := by simp [mid]
      have hright : j - mid ≤ 2 ^ h := by
        rw [pow_succ] at hlen
        dsimp [mid]
        omega
      have A := ih i mid him (by omega) hleft
      have B := ih mid j hmj hj hright
      simpa only [max_self] using
        (gapJoin (d := h + 2) A B him hmj
          (by split <;> omega) (by split <;> omega))

/-- A fixed left endpoint saves one multiplier, extending the capacity to
`2^(h+1)-1` edges at degree `h+1`. -/
def leftGap (hn : 0 < n) (h : ℕ) : ∀ j, 0 < j → j ≤ n + 1 →
    j ≤ 2 ^ (h + 1) - 1 → GapCircuit K hn 0 j (h + 1) (h + 1) := by
  induction h with
  | zero =>
    intro j hp hj hc
    have heq : j = 1 := by omega
    subst j
    exact (gapLeaf hn 0 (Nat.zero_le _)).widen (by omega) (by omega)
  | succ h ih =>
    intro j hp hj hc
    let mid := 2 ^ (h + 1) - 1
    by_cases hs : j ≤ mid
    · exact (ih j hp hj hs).widen (by omega) (by omega)
    · have hp2 : 2 ≤ 2 ^ (h + 1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos h
        omega
      have hm : 0 < mid := by dsimp [mid]; omega
      have hmj : mid < j := by omega
      have hb : j - mid ≤ 2 ^ (h + 1) := by
        change j ≤ 2 ^ ((h + 1) + 1) - 1 at hc
        rw [pow_succ] at hc
        dsimp [mid]
        omega
      let A : GapCircuit K hn 0 mid (h + 1) (h + 1) :=
        ih mid hm (by omega) (Nat.le_refl _)
      let B : GapCircuit K hn mid j (h + 2) (h + 1) :=
        regularGap hn (h + 1) mid j hmj hj hb
      simpa only [max_self] using
        (gapJoin (d := h + 2) A B hm hmj
          (by split <;> omega) (by simp))

/-- The symmetric capacity when the right endpoint is fixed. -/
def rightGap (hn : 0 < n) (h : ℕ) : ∀ i, i < n + 1 →
    n + 1 - i ≤ 2 ^ (h + 1) - 1 → GapCircuit K hn i (n + 1) (h + 1) (h + 1) := by
  induction h with
  | zero =>
    intro i hi hc
    have heq : i = n := by omega
    subst i
    exact (gapLeaf hn n le_rfl).widen (by omega) (by omega)
  | succ h ih =>
    intro i hi hc
    let cap := 2 ^ (h + 1) - 1
    by_cases hs : n + 1 - i ≤ cap
    · exact (ih i hi hs).widen (by omega) (by omega)
    · let mid := n + 1 - cap
      have hp2 : 2 ≤ 2 ^ (h + 1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos h
        omega
      have hcap : 0 < cap := by dsimp [cap]; omega
      have hmi : i < mid := by dsimp [mid]; omega
      have hmj : mid < n + 1 := by dsimp [mid]; omega
      have hright : n + 1 - mid ≤ cap := by dsimp [mid]; omega
      have hleft : mid - i ≤ 2 ^ (h + 1) := by
        change n + 1 - i ≤ 2 ^ ((h + 1) + 1) - 1 at hc
        rw [pow_succ] at hc
        dsimp [mid, cap]
        omega
      let A : GapCircuit K hn i mid (h + 2) (h + 1) :=
        regularGap hn (h + 1) i mid hmi (by omega) hleft
      let B : GapCircuit K hn mid (n + 1) (h + 1) (h + 1) :=
        ih mid hmj hright
      simpa only [max_self] using
        (gapJoin (d := h + 2) A B hmi hmj
          (by simp) (by split <;> omega))

/-- In the exact original formal encoding there is a refutation of the
claimed degree upper bound with at most five gates per variable and depth
at most four times one plus the claimed degree. -/
theorem path_refutation_degree_and_size_upper (hn : 0 < n) :
    ∃ C : Circuit K n, IsRefutation hn C.eval ∧
      C.eval.totalDegree ≤ targetDegree n ∧
      n ≤ C.gates ∧ C.gates ≤ 5 * n ∧
      C.depth ≤ 4 * (targetDegree n + 1) := by
  have hd : 0 < targetDegree n :=
    Nat.log_pos (by decide) (by omega)
  obtain ⟨h, hdegree⟩ : ∃ h, targetDegree n = h + 1 := ⟨targetDegree n - 1, by omega⟩
  let cap := 2 ^ (h + 1) - 1
  have hp : 0 < cap := by
    dsimp [cap]
    rw [pow_succ]
    have := Nat.two_pow_pos h
    omega
  have hsum : n + 1 ≤ cap + cap := by
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    change n + 2 < 2 ^ (targetDegree n + 1) at hlog
    rw [hdegree, pow_succ] at hlog
    dsimp [cap]
    omega
  let mid := min cap n
  have hm : 0 < mid := by dsimp [mid]; omega
  have hmn : mid < n + 1 := by dsimp [mid]; omega
  have hleft : mid ≤ cap := Nat.min_le_left _ _
  have hright : n + 1 - mid ≤ cap := by dsimp [mid]; omega
  let A := leftGap (K := K) hn h mid hm (by omega) hleft
  let B := rightGap (K := K) hn h mid hmn hright
  let R := gapJoin (d := h + 1) A B hm hmn (by simp) (by simp)
  refine ⟨R.circuit, ⟨R.zero, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change pathEval K hn R.circuit.eval = 1
    simpa using R.subst
  · simpa [hdegree] using R.degreeBound
  · simpa using R.gatesLower
  · simpa using R.gatesUpper
  · simpa [hdegree] using R.depthUpper

/-- A binary formula of a given depth has at most `2^depth - 1` gates. -/
theorem circuit_gates_succ_le_exp_depth (C : Circuit K n) :
    C.gates + 1 ≤ 2 ^ C.depth := by
  induction C with
  | «variable» _ => simp [Circuit.gates, Circuit.depth]
  | constant _ => simp [Circuit.gates, Circuit.depth]
  | add A B hA hB | mul A B hA hB =>
    simp only [Circuit.gates, Circuit.depth]
    rw [Nat.add_comm 1 (max A.depth B.depth), pow_succ]
    have h₁ := hA.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_max_left A.depth B.depth))
    have h₂ := hB.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_max_right A.depth B.depth))
    omega

/-- The only remaining premise of the exact original claim is the lower bound
for arbitrary, possibly nonlinear certificates. -/
theorem main_of_unrestricted_lower
    (lower : ∀ (F : Type u) [Field F], ∀ n (hn : 0 < n) (C : Poly F n),
      IsRefutation hn C → targetDegree n ≤ C.totalDegree)
    (lowerEfficient : ∀ (F : Type v) [Field F], ∀ n (hn : 0 < n) (C : Poly F n),
      IsRefutation hn C → targetDegree n ≤ C.totalDegree) : MainTheorem.{u, v} := by
  constructor
  · intro F _ n hn
    obtain ⟨C, hc, hd, _, _, _⟩ := path_refutation_degree_and_size_upper (K := F) hn
    exact ⟨⟨C.eval, hc, le_antisymm hd (lower F n hn C.eval hc)⟩, lower F n hn⟩
  · intro F _
    refine ⟨1, 5, 1, 12, 2, by decide, by decide, ?_⟩
    intro n _ hn
    have hp : 0 < n := by omega
    obtain ⟨C, hc, hd, hg₁, hg₂, ht⟩ := path_refutation_degree_and_size_upper (K := F) hp
    have hdepthLower : Nat.log 2 n ≤ C.depth := by
      have hsize : n ≤ 2 ^ C.depth :=
        hg₁.trans ((Nat.le_succ _).trans (circuit_gates_succ_le_exp_depth C))
      simpa only [Nat.log_pow (by decide : 1 < 2)] using
        (Nat.log_mono_right (b := 2) hsize)
    have hlog : 0 < Nat.log 2 n := Nat.log_pos (by decide) hn
    have hlogUpper : targetDegree n ≤ Nat.log 2 n + 1 := by
      unfold targetDegree
      rw [← Nat.log_mul_base (by decide : 1 < 2) (by omega : n ≠ 0)]
      exact Nat.log_mono_right (by omega)
    refine ⟨C, hc, le_antisymm hd (lowerEfficient F n hp C.eval hc), ?_, hg₂, ?_, ?_⟩
    · simpa using hg₁
    · simpa using hdepthLower
    · omega


end
end DirectedPathIPSSourceDegree

-- Source module: PathPebble
namespace DirectedPathIPSSourceDegree.Pebble

/-- A pebble can be cleared from a nearby predecessor. The origin has
one less unit of reach because a full board forbids its immediate toggle. -/
def Anchor (f : ℕ) (s : Finset ℕ) (x : ℕ) : Prop :=
  x < 2 ^ f ∨ ∃ a ∈ s, a < x ∧ x ≤ a + 2 ^ f

private theorem anchor_weaken {f : ℕ} {s t : Finset ℕ} {x : ℕ}
    (h : Anchor f s x) (hst : s ⊆ t) : Anchor f t x := by
  rcases h with h | ⟨a, ha, hax, hdist⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, hst ha, hax, hdist⟩

/-- If an anchor is deleted, route its dependants to its predecessor. One
extra free slot precisely doubles the distance available to those dependants. -/
private theorem anchor_after_removal {f x q : ℕ} {s t : Finset ℕ}
    (hx : Anchor f s x) (hq : Anchor f s q)
    (hkeep : ∀ a ∈ s, a < x → a ≠ q → a ∈ t) : Anchor (f + 1) t x := by
  have hpow : 2 ^ (f + 1) = 2 ^ f * 2 := Nat.pow_succ _ _
  rcases hx with hx | ⟨a, ha, hax, hd⟩
  · exact Or.inl (by rw [hpow]; omega)
  · by_cases haq : a = q
    · subst a
      rcases hq with hq | ⟨b, hb, hbq, hqd⟩
      · exact Or.inl (by rw [hpow]; omega)
      · exact Or.inr ⟨b, hkeep b hb (by omega) (by omega), by omega,
          by rw [hpow]; omega⟩
    · exact Or.inr ⟨a, hkeep a ha hax haq, hax, by rw [hpow]; omega⟩

/-- A deletion order satisfying the distance condition at every step. -/
inductive Clearable : ℕ → Finset ℕ → Prop
  | empty (f : ℕ) : Clearable f ∅
  | step {f x : ℕ} {s : Finset ℕ} (hnot : x ∉ s)
      (ha : Anchor f s x) (hrest : Clearable (f + 1) s) :
      Clearable f (insert x s)

/-- Clearing any currently anchored pebble first preserves the existence
of a complete clearing order. -/
theorem Clearable.erase {f : ℕ} {s : Finset ℕ} (h : Clearable f s)
    {q : ℕ} (hq : q ∈ s) (ha : Anchor f s q) : Clearable (f + 1) (s.erase q) := by
  induction h with
  | empty f => simp at hq
  | @step f x s hnot hx _ ih =>
    by_cases heq : q = x
    · subst q
      simpa [Finset.erase_insert hnot] using ‹Clearable (f + 1) s›
    · have hqs : q ∈ s := (Finset.mem_insert.mp hq).resolve_left heq
      have hxfull := anchor_weaken hx (Finset.subset_insert x s)
      have haq : Anchor (f + 1) s q :=
        anchor_after_removal ha hxfull (fun a h _ hne =>
          (Finset.mem_insert.mp h).resolve_left hne)
      have hax : Anchor (f + 1) (s.erase q) x :=
        anchor_after_removal hxfull ha (fun a h hx' hne =>
          Finset.mem_erase.mpr ⟨hne, (Finset.mem_insert.mp h).resolve_left (by omega)⟩)
      have hx' : x ∉ s.erase q := fun hx' => hnot (Finset.mem_erase.mp hx').2
      rw [Finset.erase_insert_of_ne (Ne.symm heq)]
      exact .step hx' hax (ih hqs haq)

/-- With `f` unused slots, distances along a removal order are bounded by
the geometric sum of the successive budgets, with a strict origin bound. -/
theorem Clearable.position_lt {f : ℕ} {s : Finset ℕ} (h : Clearable f s)
    {q : ℕ} (hq : q ∈ s) : q < 2 ^ (f + s.card) - 2 ^ f := by
  induction h generalizing q with
  | empty f => simp at hq
  | @step f x s hnot hx _ ih =>
    rw [Finset.card_insert_of_notMem hnot, show f + (s.card + 1) = f + 1 + s.card by omega]
    have hpow : 2 ^ (f + 1) = 2 ^ f * 2 := Nat.pow_succ _ _
    have hnext : 2 ^ (f + 1) ≤ 2 ^ (f + 1 + s.card) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · rcases hx with hx | ⟨a, ha, _, hd⟩
      · omega
      · have hb := ih ha
        omega
    · have hb := ih hqs
      omega

/-- The source toggle is only permitted below full occupancy; an interior
move may use the final slot if its predecessor is already present. -/
def CanPut (slots : ℕ) (s : Finset ℕ) (x : ℕ) : Prop :=
  (x = 1 ∧ s.card + 1 < slots) ∨
  (0 < x ∧ x - 1 ∈ s ∧ s.card < slots)

private theorem CanPut.room {slots x : ℕ} {s : Finset ℕ}
    (h : CanPut slots s x) : s.card < slots := by
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega

private theorem CanPut.anchor {slots x : ℕ} {s : Finset ℕ}
    (h : CanPut slots s x) : Anchor (slots - (s.card + 1)) s x := by
  rcases h with ⟨rfl, h⟩ | ⟨hx, hm, _⟩
  · apply Or.inl
    exact (by decide : 1 < 2 ^ (1 : ℕ)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  · apply Or.inr
    have hp := Nat.two_pow_pos (slots - (s.card + 1))
    exact ⟨x - 1, hm, by omega, by omega⟩

/-- Reachability by the reversible moves generated by the source and
adjacent implication constraints in the linear monomial model. -/
inductive Reachable (slots : ℕ) : Finset ℕ → Prop
  | empty : Reachable slots ∅
  | put {x : ℕ} {s : Finset ℕ} (h : Reachable slots s)
      (hnot : x ∉ s) (allow : CanPut slots s x) : Reachable slots (insert x s)
  | take {x : ℕ} {s : Finset ℕ} (h : Reachable slots (insert x s))
      (hnot : x ∉ s) (allow : CanPut slots s x) : Reachable slots s

theorem Reachable.clearable {slots : ℕ} {s : Finset ℕ} (h : Reachable slots s) :
    Clearable (slots - s.card) s := by
  induction h with
  | empty => exact .empty _
  | @put x s _ hnot allow ih =>
    have hroom := allow.room
    rw [Finset.card_insert_of_notMem hnot]
    apply Clearable.step hnot allow.anchor
    rw [show slots - (s.card + 1) + 1 = slots - s.card by omega]
    exact ih
  | @take x s _ hnot allow ih =>
    have hroom := allow.room
    have hanchor : Anchor (slots - (insert x s).card) (insert x s) x := by
      rw [Finset.card_insert_of_notMem hnot]
      exact anchor_weaken allow.anchor (Finset.subset_insert x s)
    have hout := ih.erase (Finset.mem_insert_self x s) hanchor
    rwa [Finset.erase_insert hnot, Finset.card_insert_of_notMem hnot,
      show slots - (s.card + 1) + 1 = slots - s.card by omega] at hout

/-- In a reachable state with at least one spare slot, no pebble can reach
position `2^slots - 2`. Coordinates start at one, not at zero. -/
theorem Reachable.position_lt_of_spare {slots q : ℕ} {s : Finset ℕ}
    (h : Reachable slots s) (hs : s.card < slots) (hq : q ∈ s) :
    q < 2 ^ slots - 2 := by
  have hpos := h.clearable.position_lt hq
  rw [Nat.sub_add_cancel (Nat.le_of_lt hs)] at hpos
  have hp : 2 ≤ 2 ^ (slots - s.card) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ slots - s.card by omega)
  omega

end DirectedPathIPSSourceDegree.Pebble

-- Source module: PathBoolean
namespace DirectedPathIPSSourceDegree.PathBoolean

/-- Squarefree monomial multiplication is union of variable supports. -/
@[ext] structure Support where
  vars : Finset ℕ
  deriving DecidableEq

instance : CommMonoid Support where
  one := ⟨∅⟩
  mul a b := ⟨a.vars ∪ b.vars⟩
  one_mul a := by
    apply Support.ext
    change ∅ ∪ a.vars = a.vars
    simp
  mul_one a := by
    apply Support.ext
    change a.vars ∪ ∅ = a.vars
    simp
  mul_assoc a b c := by
    apply Support.ext
    exact Finset.union_assoc a.vars b.vars c.vars
  mul_comm a b := by
    apply Support.ext
    exact Finset.union_comm a.vars b.vars

abbrev Polynomial (K : Type*) [Field K] := MonoidAlgebra K Support

noncomputable section

variable {K : Type*} [Field K]

local instance (slots : ℕ) (s : Finset ℕ) : Decidable (Pebble.Reachable slots s) :=
  Classical.propDecidable _

def monomial (s : Finset ℕ) : Polynomial K := MonoidAlgebra.single ⟨s⟩ 1

def variableAt (i : ℕ) : Polynomial K := monomial {i}

@[simp] theorem monomial_empty : monomial ∅ = (1 : Polynomial K) := rfl

@[simp] theorem monomial_mul (s t : Finset ℕ) :
    (monomial s : Polynomial K) * monomial t = monomial (s ∪ t) := by
  unfold monomial
  rw [MonoidAlgebra.single_mul_single, mul_one]
  rfl

@[simp] theorem monomial_mul_variable (s : Finset ℕ) (i : ℕ) :
    (monomial s : Polynomial K) * variableAt i = monomial (insert i s) := by
  rw [variableAt, monomial_mul, Finset.union_singleton]

@[simp] theorem variableAt_square (i : ℕ) :
    (variableAt i : Polynomial K) ^ 2 = variableAt i := by
  rw [pow_two, variableAt, monomial_mul, Finset.union_self]

/-- The indicator of legal pebble reachability, extended linearly to the
squarefree polynomial space. -/
noncomputable def linearDual (slots : ℕ) : Polynomial K →ₗ[K] K := by
  classical
  exact (Finsupp.linearCombination K (fun s : Support =>
    if Pebble.Reachable slots s.vars then 1 else 0)).comp
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] theorem linearDual_monomial (slots : ℕ) (s : Finset ℕ) :
    (linearDual slots) (monomial s : Polynomial K) =
      (if Pebble.Reachable slots s then (1 : K) else 0) := by
  classical
  simp [linearDual, monomial, Finsupp.linearCombination_single]

@[simp] theorem linearDual_one (slots : ℕ) :
    linearDual slots (1 : Polynomial K) = 1 := by
  classical
  rw [← monomial_empty, linearDual_monomial, if_pos Pebble.Reachable.empty]

private theorem reachable_insert_iff {slots x : ℕ} {s : Finset ℕ}
    (ha : Pebble.CanPut slots s x) :
    Pebble.Reachable slots (insert x s) ↔ Pebble.Reachable slots s := by
  by_cases hx : x ∈ s
  · rw [Finset.insert_eq_of_mem hx]
  · exact ⟨fun h => h.take hx ha, fun h => h.put hx ha⟩

/-- A source move under the original joint source degree budget. -/
theorem linearDual_source {d : ℕ} {s : Finset ℕ} (hs : s.card + 1 ≤ d) :
    linearDual (d + 1) (monomial s * (1 - variableAt 1) : Polynomial K) = 0 := by
  classical
  rw [mul_sub, mul_one, monomial_mul_variable, map_sub,
    linearDual_monomial, linearDual_monomial]
  have ha : Pebble.CanPut (d + 1) s 1 := Or.inl ⟨rfl, by omega⟩
  simp [reachable_insert_iff ha]

/-- An implication move can use the extra slot only after the predecessor
has appeared in the state. -/
theorem linearDual_edge {d i : ℕ} {s : Finset ℕ} (hi : 0 < i) (hs : s.card + 1 ≤ d) :
    linearDual (d + 1) (monomial s * (variableAt i * (1 - variableAt (i + 1))) : Polynomial K) = 0 := by
  classical
  rw [← mul_assoc, monomial_mul_variable, mul_sub, mul_one,
    monomial_mul_variable, map_sub, linearDual_monomial, linearDual_monomial]
  have hs' : (insert i s).card ≤ d := (Finset.card_insert_le _ _).trans hs
  have ha : Pebble.CanPut (d + 1) (insert i s) (i + 1) := by
    right
    refine ⟨by omega, ?_, by omega⟩
    simpa using Finset.mem_insert_self i s
  simp [reachable_insert_iff ha]

/-- A last-coordinate monomial of legal source degree has a spare slot.
Such a state cannot be reachable once the path is long enough. -/
theorem linearDual_sink {n d : ℕ} {s : Finset ℕ}
    (hn : 2 ^ (d + 1) - 2 ≤ n) (hs : s.card + 1 ≤ d) :
    linearDual (d + 1) (monomial s * variableAt n : Polynomial K) = 0 := by
  classical
  rw [monomial_mul_variable, linearDual_monomial]
  have hs' : (insert n s).card ≤ d := (Finset.card_insert_le _ _).trans hs
  apply if_neg
  intro h
  have hl := h.position_lt_of_spare (by omega) (Finset.mem_insert_self n s)
  omega

end
end DirectedPathIPSSourceDegree.PathBoolean

-- Source module: PathMonomial
noncomputable section

namespace DirectedPathIPSSourceDegree
namespace PathMonomial

open PathBoolean

variable {K : Type*} [Field K]

/-- A monomial with the negative literals in `H` written in the convenient
`X - 1` orientation. -/
def word (S H : Finset ℕ) : Polynomial K :=
  monomial (S \ H) * ∏ x ∈ H, (variableAt x - 1)

/-- Images of the formal placeholders in the squarefree Boolean algebra.
Indices of original inputs are shifted to the positive path coordinates. -/
def imageVar {n : ℕ} (hn : 0 < n) : DirectedPathIPSSourceDegree.Var n → Polynomial K
  | .input i => variableAt (i.val + 1)
  | .source => 1 - variableAt 1
  | .edge i => variableAt (i.val + 1) * (1 - variableAt (i.val + 2))
  | .sink => variableAt n
  | .booleanAxiom _ => 0

/-- The placeholder kinds other than original inputs. -/
def nonInput {n : ℕ} : DirectedPathIPSSourceDegree.Var n → Prop
  | .input _ => False
  | .source | .edge _ | .sink | .booleanAxiom _ => True

/-- A list contains at least one non-input placeholder. -/
def hasNonInput {n : ℕ} (xs : List (DirectedPathIPSSourceDegree.Var n)) : Prop :=
  ∃ v ∈ xs, nonInput v

/-- Positive coordinates contributed by one placeholder. -/
def positiveSupport {n : ℕ} : DirectedPathIPSSourceDegree.Var n → Finset ℕ
  | .input i => {i.val + 1}
  | .source => ∅
  | .edge i => {i.val + 1}
  | .sink => {n}
  | .booleanAxiom _ => ∅

/-- Negative coordinates contributed by one placeholder. -/
def negativeSupport {n : ℕ} : DirectedPathIPSSourceDegree.Var n → Finset ℕ
  | .input _ => ∅
  | .source => {1}
  | .edge i => {i.val + 2}
  | .sink => ∅
  | .booleanAxiom _ => ∅

def listPositiveSupport {n : ℕ} (xs : List (DirectedPathIPSSourceDegree.Var n)) :
    Finset ℕ :=
  xs.foldr (fun v s => positiveSupport v ∪ s) ∅

def listNegativeSupport {n : ℕ} (xs : List (DirectedPathIPSSourceDegree.Var n)) :
    Finset ℕ :=
  xs.foldr (fun v s => negativeSupport v ∪ s) ∅

/-- Degree cost of a compatible signed support. -/
def cost (A H : Finset ℕ) : ℕ :=
  A.card + if 1 ∈ H then 1 else 0

theorem cost_union_le (A H B J : Finset ℕ) :
    cost (A ∪ B) (H ∪ J) ≤ cost A H + cost B J := by
  have hcard : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
  have hflag : (if 1 ∈ H ∪ J then 1 else 0) ≤
      (if 1 ∈ H then 1 else 0) + (if 1 ∈ J then 1 else 0) := by
    by_cases hH : 1 ∈ H <;> by_cases hJ : 1 ∈ J <;>
      simp [hH, hJ, Finset.mem_union]
  unfold cost
  omega

theorem cost_atom_le_one {n : ℕ} (v : DirectedPathIPSSourceDegree.Var n) :
    cost (positiveSupport v) (negativeSupport v) ≤ 1 := by
  cases v <;> simp [cost, positiveSupport, negativeSupport] <;> omega

theorem list_cost_le_length {n : ℕ}
    (xs : List (DirectedPathIPSSourceDegree.Var n)) :
    cost (listPositiveSupport xs) (listNegativeSupport xs) ≤ xs.length := by
  induction xs with
  | nil => simp [cost, listPositiveSupport, listNegativeSupport]
  | cons v xs ih =>
      change cost (positiveSupport v ∪ listPositiveSupport xs)
        (negativeSupport v ∪ listNegativeSupport xs) ≤ xs.length + 1
      have hcostv := cost_atom_le_one v
      calc
        cost (positiveSupport v ∪ listPositiveSupport xs)
            (negativeSupport v ∪ listNegativeSupport xs) ≤
            cost (positiveSupport v) (negativeSupport v) +
              cost (listPositiveSupport xs) (listNegativeSupport xs) :=
          cost_union_le _ _ _ _
        _ ≤ 1 + xs.length := by omega
        _ = xs.length + 1 := by omega


@[simp] theorem imageVar_input {n : ℕ} (hn : 0 < n) (i : Fin n) :
    imageVar (K := K) hn (.input i) = variableAt (i.val + 1) := rfl

@[simp] theorem imageVar_source {n : ℕ} (hn : 0 < n) :
    imageVar (K := K) hn .source = 1 - variableAt 1 := rfl

@[simp] theorem imageVar_edge {n : ℕ} (hn : 0 < n) (i : Fin (n - 1)) :
    imageVar (K := K) hn (.edge i) = variableAt (i.val + 1) * (1 - variableAt (i.val + 2)) := rfl

@[simp] theorem imageVar_sink {n : ℕ} (hn : 0 < n) :
    imageVar (K := K) hn .sink = variableAt n := rfl

@[simp] theorem imageVar_booleanAxiom {n : ℕ} (hn : 0 < n) (i : Fin n) :
    imageVar (K := K) hn (.booleanAxiom i) = 0 := rfl

@[simp] theorem word_singleton_pos (x : ℕ) :
    word {x} ∅ = (variableAt x : Polynomial K) := by
  simp [word, variableAt]

@[simp] theorem imageVar_input_word {n : ℕ} (hn : 0 < n) (i : Fin n) :
    imageVar (K := K) hn (.input i) = word {i.val + 1} ∅ := by
  simp [imageVar]

@[simp] theorem imageVar_sink_word {n : ℕ} (hn : 0 < n) :
    imageVar (K := K) hn .sink = word {n} ∅ := by
  simp [imageVar]


/-- Positive and negative copies of one Boolean coordinate annihilate. -/
theorem positive_mul_negative (x : ℕ) :
    (variableAt x : Polynomial K) * (1 - variableAt x) = 0 := by
  calc
    (variableAt x : Polynomial K) * (1 - variableAt x) =
        variableAt x - variableAt x * variableAt x := by ring
    _ = variableAt x - variableAt x := by
      rw [← pow_two, variableAt_square]
    _ = 0 := sub_self _

/-- Repeated negative literals are idempotent in the Boolean algebra. -/
theorem negative_idempotent (x : ℕ) :
    (1 - variableAt x : Polynomial K) ^ 2 = 1 - variableAt x := by
  rw [sub_sq, variableAt_square]
  ring
def negativeProduct (H : Finset ℕ) : Polynomial K :=
  ∏ x ∈ H, (1 - variableAt x)

private theorem negativeProduct_insert {H : Finset ℕ} {x : ℕ} (hx : x ∉ H) :
    negativeProduct (K := K) (insert x H) =
      (1 - variableAt x) * negativeProduct (K := K) H := by
  simp [negativeProduct, hx]

private theorem negativeProduct_absorb {H : Finset ℕ} {x : ℕ} (hx : x ∈ H) :
    (1 - variableAt x : Polynomial K) * negativeProduct (K := K) H =
      negativeProduct (K := K) H := by
  have heq : negativeProduct (K := K) H =
      (1 - variableAt x) * negativeProduct (K := K) (H.erase x) := by
    rw [← Finset.insert_erase hx]
    rw [Finset.erase_insert (Finset.notMem_erase x H)]
    exact negativeProduct_insert (K := K) (Finset.notMem_erase x H)
  rw [heq, ← mul_assoc, ← pow_two, negative_idempotent]

theorem negativeProduct_union (H J : Finset ℕ) :
    negativeProduct (K := K) H * negativeProduct (K := K) J =
      negativeProduct (K := K) (H ∪ J) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [negativeProduct]
  | @insert x J hx ih =>
      rw [negativeProduct_insert (K := K) hx]
      calc
        negativeProduct (K := K) H * ((1 - variableAt x) * negativeProduct (K := K) J) =
            (1 - variableAt x) * (negativeProduct (K := K) H * negativeProduct (K := K) J) := by ac_rfl
        _ = (1 - variableAt x) * negativeProduct (K := K) (H ∪ J) := by rw [ih]
        _ = negativeProduct (K := K) (H ∪ insert x J) := by
          rw [Finset.union_insert]
          by_cases hxU : x ∈ H ∪ J
          · rw [Finset.insert_eq_of_mem hxU]
            exact negativeProduct_absorb (K := K) hxU
          · rw [negativeProduct_insert (K := K) hxU]

/-- A positive/negative support pair, before converting to `word`'s
`X - 1` orientation. -/
def signedMonomial (A H : Finset ℕ) : Polynomial K :=
  monomial A * negativeProduct H

/-- Multiplication unions both support sets; repeated negative literals are
handled by `negativeProduct_union`. -/
theorem signedMonomial_mul (A H B J : Finset ℕ) :
    signedMonomial (K := K) A H * signedMonomial B J =
      signedMonomial (A ∪ B) (H ∪ J) := by
  calc
    (monomial A * negativeProduct H) * (monomial B * negativeProduct J) =
        (monomial A * monomial B) * (negativeProduct H * negativeProduct J) := by ac_rfl
    _ = monomial (A ∪ B) * negativeProduct (H ∪ J) := by
      rw [monomial_mul, negativeProduct_union]

/-- A positive/negative collision makes its signed support pair vanish. -/
theorem signedMonomial_conflict {A H : Finset ℕ} {x : ℕ}
    (hxA : x ∈ A) (hxH : x ∈ H) :
    signedMonomial (K := K) A H = 0 := by
  have hA : monomial (K := K) A =
      monomial (K := K) (A.erase x) * variableAt x := by
    calc
      monomial A = monomial (insert x (A.erase x)) := by rw [Finset.insert_erase hxA]
      _ = monomial (A.erase x) * variableAt x := by rw [monomial_mul_variable]
  have hH : negativeProduct (K := K) H =
      (1 - variableAt x) * negativeProduct (K := K) (H.erase x) := by
    rw [← Finset.insert_erase hxH, Finset.erase_insert (Finset.notMem_erase x H)]
    exact negativeProduct_insert (K := K) (Finset.notMem_erase x H)
  unfold signedMonomial
  rw [hA, hH]
  calc
    (monomial (A.erase x) * variableAt x) *
        ((1 - variableAt x) * negativeProduct (K := K) (H.erase x)) =
        (monomial (A.erase x) * negativeProduct (K := K) (H.erase x)) *
          (variableAt x * (1 - variableAt x)) := by ac_rfl
    _ = 0 := by rw [positive_mul_negative]; simp
/-- Every non-Boolean atom is exactly its positive/negative support pair. -/
theorem imageVar_signed {n : ℕ} (hn : 0 < n) (v : DirectedPathIPSSourceDegree.Var n)
    (hv : ∀ i, v ≠ .booleanAxiom i) :
    imageVar (K := K) hn v =
      signedMonomial (K := K) (positiveSupport v) (negativeSupport v) := by
  cases v with
  | input i =>
      simp [imageVar, signedMonomial, positiveSupport, negativeSupport, negativeProduct,
        variableAt]
  | source => simp [imageVar, signedMonomial, positiveSupport, negativeSupport, negativeProduct]
  | edge i =>
      simp [imageVar, signedMonomial, positiveSupport, negativeSupport, negativeProduct,
        variableAt]
  | sink =>
      simp [imageVar, signedMonomial, positiveSupport, negativeSupport, negativeProduct,
        variableAt]
  | booleanAxiom i => exact (hv i rfl).elim

/-- Products of placeholder images normalize to zero or one signed support
pair. -/
theorem normalize_image_list_signed {n : ℕ} (hn : 0 < n)
    (xs : List (DirectedPathIPSSourceDegree.Var n)) :
    List.prod (xs.map (imageVar (K := K) hn)) = 0 ∨
      List.prod (xs.map (imageVar (K := K) hn)) =
        signedMonomial (K := K) (listPositiveSupport xs) (listNegativeSupport xs) := by
  induction xs with
  | nil =>
      right
      simp [listPositiveSupport, listNegativeSupport, signedMonomial, negativeProduct]
  | cons v xs ih =>
      by_cases hbool : ∃ i, v = .booleanAxiom i
      · obtain ⟨i, rfl⟩ := hbool
        left
        simp [imageVar]
      · have hv : imageVar (K := K) hn v =
            signedMonomial (K := K) (positiveSupport v) (negativeSupport v) :=
          imageVar_signed hn v (fun i h => hbool ⟨i, h⟩)
        simp only [List.map_cons, List.prod_cons]
        rw [hv]
        rcases ih with hzero | hpair
        · left
          simp [hzero]
        · right
          rw [hpair, signedMonomial_mul]
          simp [listPositiveSupport, listNegativeSupport]

theorem mem_listPositiveSupport_iff {n : ℕ}
    (xs : List (DirectedPathIPSSourceDegree.Var n)) (x : ℕ) :
    x ∈ listPositiveSupport xs ↔ ∃ v ∈ xs, x ∈ positiveSupport v := by
  induction xs with
  | nil => simp [listPositiveSupport]
  | cons v xs ih =>
      change x ∈ positiveSupport v ∪ listPositiveSupport xs ↔
        ∃ w ∈ v :: xs, x ∈ positiveSupport w
      simp [Finset.mem_union, ih]

theorem mem_listNegativeSupport_iff {n : ℕ}
    (xs : List (DirectedPathIPSSourceDegree.Var n)) (x : ℕ) :
    x ∈ listNegativeSupport xs ↔ ∃ v ∈ xs, x ∈ negativeSupport v := by
  induction xs with
  | nil => simp [listNegativeSupport]
  | cons v xs ih =>
      change x ∈ negativeSupport v ∪ listNegativeSupport xs ↔
        ∃ w ∈ v :: xs, x ∈ negativeSupport w
      simp [Finset.mem_union, ih]

theorem negativeSupport_predecessor {n : ℕ}
    (xs : List (DirectedPathIPSSourceDegree.Var n)) {h : ℕ}
    (hh : h ∈ listNegativeSupport xs) :
    h = 1 ∨ (1 < h ∧ h - 1 ∈ listPositiveSupport xs) := by
  rcases (mem_listNegativeSupport_iff xs h).mp hh with ⟨v, hv, hmem⟩
  cases v with
  | input i => simp [negativeSupport] at hmem
  | source =>
      simp [negativeSupport] at hmem
      exact Or.inl hmem
  | edge i =>
      simp [negativeSupport] at hmem
      subst h
      refine Or.inr ⟨by omega, ?_⟩
      apply (mem_listPositiveSupport_iff xs (i.val + 1)).mpr
      exact ⟨.edge i, hv, by simp [positiveSupport]⟩
  | sink => simp [negativeSupport] at hmem
  | booleanAxiom i => simp [negativeSupport] at hmem

def hasBooleanAxiom {n : ℕ} (xs : List (DirectedPathIPSSourceDegree.Var n)) : Prop :=
  ∃ v ∈ xs, ∃ i, v = .booleanAxiom i

theorem image_list_zero_of_boolean {n : ℕ} (hn : 0 < n)
    (xs : List (DirectedPathIPSSourceDegree.Var n)) (h : hasBooleanAxiom xs) :
    List.prod (xs.map (imageVar (K := K) hn)) = 0 := by
  induction xs with
  | nil =>
      rcases h with ⟨v, hv, i, _⟩
      simp at hv
  | cons v xs ih =>
      rcases h with ⟨w, hw, i, hwi⟩
      simp only [List.mem_cons] at hw
      rcases hw with hw | hw
      · subst w
        subst v
        simp [imageVar]
      · have hzero := ih ⟨w, hw, i, hwi⟩
        simp only [List.map_cons, List.prod_cons]
        rw [hzero]
        simp

theorem no_boolean_of_nonzero_product {n : ℕ} (hn : 0 < n)
    (xs : List (DirectedPathIPSSourceDegree.Var n))
    (hprod : List.prod (xs.map (imageVar (K := K) hn)) ≠ 0) :
    ∀ v ∈ xs, ∀ i, v ≠ .booleanAxiom i := by
  intro v hv i hvi
  apply hprod
  exact image_list_zero_of_boolean hn xs ⟨v, hv, i, hvi⟩

theorem nonInput_support_property {n : ℕ}
    (xs : List (DirectedPathIPSSourceDegree.Var n)) (hni : hasNonInput xs)
    (hbool : ∀ v ∈ xs, ∀ i, v ≠ .booleanAxiom i) :
    (listNegativeSupport xs).Nonempty ∨ n ∈ listPositiveSupport xs := by
  rcases hni with ⟨v, hv, hnon⟩
  cases v with
  | input i => simp [nonInput] at hnon
  | source =>
      left
      refine ⟨1, (mem_listNegativeSupport_iff xs 1).mpr ?_⟩
      exact ⟨.source, hv, by simp [negativeSupport]⟩
  | edge i =>
      left
      refine ⟨i.val + 2, (mem_listNegativeSupport_iff xs _).mpr ?_⟩
      exact ⟨.edge i, hv, by simp [negativeSupport]⟩
  | sink =>
      right
      apply (mem_listPositiveSupport_iff xs n).mpr
      exact ⟨.sink, hv, by simp [positiveSupport]⟩
  | booleanAxiom i => exact (hbool _ hv i rfl).elim

theorem cost_eq_degree {A H : Finset ℕ} (hdisj : Disjoint A H) :
    (A ∪ H).card - (H.erase 1).card = cost A H := by
  by_cases h1 : 1 ∈ H
  · have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨1, h1⟩
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem h1]
    simp only [cost, if_pos h1]
    omega
  · rw [Finset.card_union_of_disjoint hdisj, Finset.erase_eq_of_notMem h1]
    simp only [cost, if_neg h1]
    omega

private theorem negativeProduct_orientation (H : Finset ℕ) :
    (∏ x ∈ H, (variableAt x - 1)) =
      (-1 : K) ^ H.card • negativeProduct (K := K) H := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [negativeProduct]
  | @insert x H hx ih =>
      rw [Finset.prod_insert hx, negativeProduct_insert (K := K) hx,
        Finset.card_insert_of_notMem hx, ih]
      have hfactor : (variableAt x - 1 : Polynomial K) =
          (-1 : K) • (1 - variableAt x) := by
        rw [neg_one_smul]
        ring
      rw [hfactor, pow_succ]
      calc
        (-1 : K) • (1 - variableAt x) *
            ((-1 : K) ^ H.card • negativeProduct H) =
            (-1 : K) • ((1 - variableAt x) *
              ((-1 : K) ^ H.card • negativeProduct H)) := by
                rw [smul_mul_assoc]
        _ = (-1 : K) • ((-1 : K) ^ H.card •
              ((1 - variableAt x) * negativeProduct H)) := by
                rw [mul_smul_comm]
        _ = ((-1 : K) * (-1 : K) ^ H.card) •
              ((1 - variableAt x) * negativeProduct H) := by rw [smul_smul]
        _ = ((-1 : K) ^ H.card * (-1 : K)) •
              ((1 - variableAt x) * negativeProduct H) := by congr 1 <;> ring
/-- Changing all negative factors from `1 - X` to `X - 1` contributes one
minus sign per distinct negative coordinate. -/
theorem word_union_signed (A H : Finset ℕ) (hdisj : Disjoint A H) :
    word (A ∪ H) H =
      (-1 : K) ^ H.card • signedMonomial (K := K) A H := by
  classical
  have hdiff : (A ∪ H) \ H = A := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxnot⟩
      · exact hx
      · exact False.elim (hxnot hx)
    · intro hxA
      exact ⟨Or.inl hxA, fun hxH =>
        (Finset.disjoint_left.mp hdisj) hxA hxH⟩
  simp only [word, hdiff, signedMonomial]
  rw [negativeProduct_orientation]
  simp [smul_mul_assoc]

theorem signedMonomial_eq_smul_word {A H : Finset ℕ} (hdisj : Disjoint A H) :
    signedMonomial (K := K) A H =
      (-1 : K) ^ H.card • word (A ∪ H) H := by
  have hsquare : (-1 : K) ^ H.card * (-1 : K) ^ H.card = 1 := by
    rw [← pow_add]
    have hdouble : H.card + H.card = 2 * H.card := by omega
    rw [hdouble, pow_mul]
    norm_num
  rw [word_union_signed A H hdisj, smul_smul, hsquare, one_smul]

/-- The source has the negative literal at the first path coordinate. -/
theorem imageVar_source_word {n : ℕ} (hn : 0 < n) :
    imageVar (K := K) hn .source =
      (-1 : K) • word {1} {1} := by
  simp [imageVar, word]

/-- An edge contributes its head as a negative literal and its tail as a
positive literal. -/
theorem imageVar_edge_word {n : ℕ} (hn : 0 < n) (i : Fin (n - 1)) :
    imageVar (K := K) hn (.edge i) =
      (-1 : K) • word {i.val + 1, i.val + 2} {i.val + 2} := by
  have hne : i.val + 1 ≠ i.val + 2 := by omega
  simp [imageVar, word, hne, variableAt, monomial_mul]
  ring


/-- Exact normalization of every list containing a non-input placeholder.
Conflicting positive and negative literals annihilate; otherwise supports
union, and the resulting signed support converts to `word`. -/
theorem normalize_image_list {n : ℕ} (hn : 0 < n)
    (xs : List (DirectedPathIPSSourceDegree.Var n)) (hnon : hasNonInput xs) :
    ∃ (c : K) (S H : Finset ℕ),
      List.prod (xs.map (imageVar (K := K) hn)) = 0 ∨
      (List.prod (xs.map (imageVar (K := K) hn)) = c • word S H ∧
        H ⊆ S ∧
        (∀ h ∈ H, h = 1 ∨ (1 < h ∧ h - 1 ∈ S \ H)) ∧
        S.card - (H.erase 1).card ≤ xs.length ∧
        (H.Nonempty ∨ n ∈ S)) := by
  classical
  by_cases hb : hasBooleanAxiom xs
  · refine ⟨0, ∅, ∅, Or.inl ?_⟩
    exact image_list_zero_of_boolean hn xs hb
  · rcases normalize_image_list_signed (K := K) hn xs with hzero | hpair
    · exact ⟨0, ∅, ∅, Or.inl hzero⟩
    · let A := listPositiveSupport xs
      let H := listNegativeSupport xs
      have hpair' : List.prod (xs.map (imageVar (K := K) hn)) =
          signedMonomial (K := K) A H := by simpa [A, H] using hpair
      by_cases hconf : ∃ x, x ∈ A ∧ x ∈ H
      · obtain ⟨x, hxA, hxH⟩ := hconf
        refine ⟨0, ∅, ∅, Or.inl ?_⟩
        rw [hpair', signedMonomial_conflict hxA hxH]
      · have hdisj : Disjoint A H := Finset.disjoint_left.mpr (by
          intro x hxA hxH
          exact hconf ⟨x, hxA, hxH⟩)
        have hboolFree : ∀ v ∈ xs, ∀ i, v ≠ .booleanAxiom i := by
          intro v hv i hvi
          exact hb ⟨v, hv, i, hvi⟩
        refine ⟨(-1 : K) ^ H.card, A ∪ H, H, Or.inr ?_⟩
        refine ⟨?_, Finset.subset_union_right, ?_, ?_, ?_⟩
        · rw [hpair', signedMonomial_eq_smul_word hdisj]
        · intro h hh
          rcases negativeSupport_predecessor xs hh with hone | ⟨hgt, hprev⟩
          · exact Or.inl hone
          · right
            refine ⟨hgt, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left H hprev, ?_⟩⟩
            intro hhH
            exact (Finset.disjoint_left.mp hdisj) hprev hhH
        · have hcost := list_cost_le_length xs
          rw [cost_eq_degree hdisj]
          simpa [A, H] using hcost
        · rcases nonInput_support_property xs hnon hboolFree with hH | hnA
          · exact Or.inl hH
          · exact Or.inr (Finset.mem_union_left H hnA)
end PathMonomial
end DirectedPathIPSSourceDegree
end

-- Source module: PathWeight
namespace DirectedPathIPSSourceDegree.PathBoolean

noncomputable section
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Extend any assignment to the squarefree basis linearly. -/
def evaluateWeight (w : Finset ℕ → K) : Polynomial K →ₗ[K] K :=
  (Finsupp.linearCombination K (fun s : Support => w s.vars)).comp
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] theorem evaluateWeight_monomial (w : Finset ℕ → K) (s : Finset ℕ) :
    evaluateWeight w (monomial s) = w s := by
  simp [evaluateWeight, monomial, Finsupp.linearCombination_single]

theorem evaluateWeight_agrees (w z : Finset ℕ → K) (p : Polynomial K)
    (h : ∀ s ∈ p.coeff.support, w s.vars = z s.vars) :
    evaluateWeight w p = evaluateWeight z p := by
  simp only [evaluateWeight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [h s hs]

/-- Sum over any finite set containing the support of the polynomial. -/
theorem evaluateWeight_eq_sum (w : Finset ℕ → K) (p : Polynomial K)
    (B : Finset (Finset ℕ))
    (h : ∀ s ∈ p.coeff.support, s.vars ∈ B) :
    evaluateWeight w p = ∑ s ∈ B, p.coeff ⟨s⟩ * w s := by
  let mk : Finset ℕ ↪ Support := ⟨Support.mk, fun _ _ h => congrArg Support.vars h⟩
  have hsub : p.coeff.support ⊆ B.map mk := by
    intro s hs
    exact Finset.mem_map.mpr ⟨s.vars, h s hs, by cases s; rfl⟩
  calc
    evaluateWeight w p = ∑ s ∈ B.map mk, p.coeff s * w s.vars := by
      simp only [evaluateWeight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        smul_eq_mul]
      apply Finset.sum_subset hsub
      intro s _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
    _ = _ := Finset.sum_map B mk (fun s => p.coeff s * w s.vars)

/-- A linear extension on a support set is determined by its monomial values. -/
theorem evaluateWeight_of_linearMap (L : Polynomial K →ₗ[K] K) :
    evaluateWeight (fun s => L (monomial s)) = L := by
  apply LinearMap.ext
  intro p
  have hsum : ∑ s ∈ p.coeff.support, (p.coeff s) • monomial s.vars = p := by
    apply MonoidAlgebra.coeff_injective
    simp only [map_sum, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
      monomial, MonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul,
      mul_one]
    exact Finsupp.sum_single p.coeff
  conv_rhs => rw [← hsum]
  simp [evaluateWeight, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

end
end DirectedPathIPSSourceDegree.PathBoolean

-- Source module: PathWordAlgebra
namespace DirectedPathIPSSourceDegree.PathMonomial
open PathBoolean

noncomputable section
open scoped BigOperators

variable {K : Type*} [Field K]

@[simp] theorem word_empty (S : Finset ℕ) : (word S ∅ : Polynomial K) = monomial S := by
  simp [word]

/-- Changing one positive letter to a negative letter only creates a term
whose support has lost that letter. -/
theorem word_insert_head {S H : Finset ℕ} {i : ℕ} (hi : i ∈ S) (hn : i ∉ H) :
    (word S (insert i H) : Polynomial K) = word S H - word (S.erase i) H := by
  have hleft : S \ insert i H = S.erase i \ H := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  have hright : insert i (S.erase i \ H) = S \ H := by
    ext j
    by_cases hji : j = i
    · subst j; simp [hi, hn]
    · simp [hji]
  unfold word
  rw [Finset.prod_insert hn, hleft, ← hright, ← monomial_mul_variable]
  ring

/-- Each word has leading coefficient one on its full support and only
proper-subset terms below it. -/
theorem word_coeff_properties {S H : Finset ℕ} (hH : H ⊆ S) :
    (∀ T ∈ (word S H : Polynomial K).coeff.support, T.vars ⊆ S) ∧
    (word S H : Polynomial K).coeff ⟨S⟩ = 1 := by
  classical
  induction H using Finset.induction_on generalizing S with
  | empty =>
    rw [word_empty]
    constructor
    · intro T hT
      have hh := Finsupp.support_single_subset (a := (⟨S⟩ : Support)) (b := (1 : K))
      have hE := Finset.mem_singleton.mp (hh hT)
      simpa [hE]
    · simp [monomial]
  | @insert i H hiH ih =>
    have hiS : i ∈ S := hH (Finset.mem_insert_self _ _)
    have hsub : H ⊆ S := (Finset.subset_insert _ _).trans hH
    have hsub' : H ⊆ S.erase i := Finset.subset_erase.mpr ⟨hsub, hiH⟩
    have hl := ih hsub
    have hr := ih hsub'
    rw [word_insert_head hiS hiH]
    constructor
    · intro T hT
      by_contra hbad
      have hL : (word S H : Polynomial K).coeff T = 0 :=
        Finsupp.notMem_support_iff.mp (fun hm => hbad (hl.1 T hm))
      have hR : (word (S.erase i) H : Polynomial K).coeff T = 0 :=
        Finsupp.notMem_support_iff.mp (fun hm => hbad ((hr.1 T hm).trans (Finset.erase_subset _ _)))
      have hh := Finsupp.mem_support_iff.mp hT
      change (word S H : Polynomial K).coeff T - (word (S.erase i) H : Polynomial K).coeff T ≠ 0 at hh
      simp [hL, hR] at hh
    · have hR : (word (S.erase i) H : Polynomial K).coeff ⟨S⟩ = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hm
        have hcontr := hr.1 ⟨S⟩ hm hiS
        simpa using hcontr
      change (word S H : Polynomial K).coeff ⟨S⟩ - (word (S.erase i) H : Polynomial K).coeff ⟨S⟩ = 1
      simp [hl.2, hR]

/-- Linear annihilation of monomial multiples extends to negative letters. -/
theorem map_word_mul_eq_zero (L : Polynomial K →ₗ[K] K) (G : Polynomial K)
    {S H : Finset ℕ} (hH : H ⊆ S)
    (hM : ∀ T ⊆ S, L (monomial T * G) = 0) : L (word S H * G) = 0 := by
  induction H using Finset.induction_on generalizing S with
  | empty => simpa only [word_empty] using hM S (Finset.Subset.refl S)
  | @insert i H hnot ih =>
    have hi : i ∈ S := hH (Finset.mem_insert_self _ _)
    have hs : H ⊆ S := (Finset.subset_insert _ _).trans hH
    have he : H ⊆ S.erase i := Finset.subset_erase.mpr ⟨hs, hnot⟩
    rw [word_insert_head hi hnot, sub_mul, map_sub, ih hs hM,
      ih he (fun T hT => hM T (hT.trans (Finset.erase_subset _ _))), sub_zero]

private theorem word_extract_edge {S H : Finset ℕ} {i : ℕ} (hi : i ∈ H)
    (ht : i - 1 ∈ S \ H) :
    (word S H : Polynomial K) =
      -(word ((S.erase i).erase (i - 1)) (H.erase i) *
        (variableAt (i - 1) * (1 - variableAt i))) := by
  have htail : i - 1 ∈ S := (Finset.mem_sdiff.mp ht).1
  have hn : i - 1 ∉ H := (Finset.mem_sdiff.mp ht).2
  have hrepl : insert (i - 1) ((S.erase i).erase (i - 1) \ H.erase i) = S \ H := by
    ext j
    by_cases he : j = i
    · subst j
      have hne : i ≠ i - 1 := fun h => hn (h ▸ hi)
      simp [hi, hne]
    · by_cases he' : j = i - 1
      · subst j; simp [htail, hn]
      · simp [he, he']
  unfold word
  rw [← Finset.prod_erase_mul H (fun j => (variableAt j - 1 : Polynomial K)) hi,
    ← hrepl, ← monomial_mul_variable]
  ring

/-- At low support there is always room to keep a single internal edge
and expand the other negative letters into ordinary monomials. -/
theorem linearDual_word_edge {d i : ℕ} {S H : Finset ℕ} (hH : H ⊆ S)
    (hi : i ∈ H) (hip : 1 < i) (ht : i - 1 ∈ S \ H) (hs : S.card ≤ d + 1) :
    linearDual (d + 1) (word S H : Polynomial K) = 0 := by
  let R := (S.erase i).erase (i - 1)
  let J := H.erase i
  have hJ : J ⊆ R := by
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_erase.mpr ⟨hj'.1, hH hj'.2⟩⟩
    intro he
    exact (Finset.mem_sdiff.mp ht).2 (he ▸ hj'.2)
  have ht' : i - 1 ∈ S.erase i := Finset.mem_erase.mpr
    ⟨by omega, (Finset.mem_sdiff.mp ht).1⟩
  have hcard : R.card = S.card - 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem ht', Finset.card_erase_of_mem (hH hi)]
    omega
  have hd : R.card + 1 ≤ d := by
    have hpos := Finset.card_pos.mpr ⟨i - 1, ht'⟩
    rw [Finset.card_erase_of_mem (hH hi)] at hpos
    omega
  have hnext : (i - 1) + 1 = i := by omega
  have hL := map_word_mul_eq_zero (linearDual (d + 1))
    (variableAt (i - 1) * (1 - variableAt i) : Polynomial K) hJ
    (fun T hT => by
      rw [← hnext]
      exact linearDual_edge (by omega) (by have := Finset.card_le_card hT; omega))
  rw [word_extract_edge hi ht, map_neg, hL, neg_zero]

theorem linearDual_word_source {d : ℕ} {S : Finset ℕ} (h : 1 ∈ S) (hd : S.card ≤ d) :
    linearDual (d + 1) (word S {1} : Polynomial K) = 0 := by
  have hcard : (S.erase 1).card + 1 ≤ d := by
    have hp := Finset.card_pos.mpr ⟨1, h⟩
    rw [Finset.card_erase_of_mem h]
    omega
  have hx : (monomial S : Polynomial K) = monomial (S.erase 1) * variableAt 1 := by
    rw [monomial_mul_variable, Finset.insert_erase h]
  have hy := linearDual_source (K := K) hcard
  rw [mul_sub, mul_one, ← hx] at hy
  rw [show ({1} : Finset ℕ) = insert 1 ∅ from rfl,
    word_insert_head h (Finset.notMem_empty _), word_empty, word_empty,
    ← neg_sub, map_neg, hy, neg_zero]

theorem linearDual_monomial_sink {n d : ℕ} {S : Finset ℕ}
    (hn : 2 ^ (d + 1) - 2 ≤ n) (h : n ∈ S) (hd : S.card ≤ d) :
    linearDual (d + 1) (monomial S : Polynomial K) = 0 := by
  have hc : (S.erase n).card + 1 ≤ d := by
    have hp := Finset.card_pos.mpr ⟨n, h⟩
    rw [Finset.card_erase_of_mem h]
    omega
  simpa only [monomial_mul_variable, Finset.insert_erase h] using
    (linearDual_sink (K := K) hn hc)

end
end DirectedPathIPSSourceDegree.PathMonomial

-- Source module: PathMatching
namespace DirectedPathMatching

/-- A set of heads has no consecutive pair. -/
def Independent (H : Finset ℕ) : Prop := ∀ i ∈ H, i + 1 ∉ H

/-- Valid configurations are independent subsets of the permitted heads. -/
def Valid (E H : Finset ℕ) : Prop := H ⊆ E ∧ Independent H

/-- A legal single insertion. -/
def InsertMove (E : Finset ℕ) (H J : Finset ℕ) : Prop :=
  ∃ i, i ∉ H ∧ J = insert i H ∧ Valid E J

/-- A legal single deletion. -/
def DeleteMove (E : Finset ℕ) (H J : Finset ℕ) : Prop :=
  ∃ i, i ∈ H ∧ J = H.erase i ∧ Valid E J

/-- A legal exchange, with the exact erase-then-insert equation exposed. -/
def ExchangeMove (E : Finset ℕ) (H J : Finset ℕ) : Prop :=
  ∃ i j, i ∈ H ∧ j ∉ H ∧ J = insert j (H.erase i) ∧ Valid E J

/-- One permitted reconfiguration step. -/
def Move (E : Finset ℕ) (H J : Finset ℕ) : Prop :=
  InsertMove E H J ∨ DeleteMove E H J ∨ ExchangeMove E H J

/-- Reconfiguration paths, including the empty path. -/
def Reachable (E : Finset ℕ) (H J : Finset ℕ) : Prop :=
  Relation.ReflTransGen (Move E) H J

 theorem reachable_refl (E H : Finset ℕ) : Reachable E H H :=
  Relation.ReflTransGen.refl

 theorem reachable_trans {E H J K : Finset ℕ}
    (h₁ : Reachable E H J) (h₂ : Reachable E J K) : Reachable E H K :=
  Relation.ReflTransGen.trans h₁ h₂

 theorem reachable_step {E H J : Finset ℕ} (h : Move E H J) : Reachable E H J :=
  Relation.ReflTransGen.single h

 theorem insert_move_card {E H J : Finset ℕ} (h : InsertMove E H J) :
    H.card + 1 = J.card := by
  rcases h with ⟨i, hi, rfl, _⟩
  simp [hi]

 theorem delete_move_card {E H J : Finset ℕ} (h : DeleteMove E H J) :
    J.card + 1 = H.card := by
  rcases h with ⟨i, hi, rfl, _⟩
  simpa using Finset.card_erase_add_one hi

 theorem exchange_move_card {E H J : Finset ℕ} (h : ExchangeMove E H J) :
    J.card = H.card := by
  rcases h with ⟨i, j, hi, hj, rfl, _⟩
  have hcard : 0 < H.card := Finset.card_pos.mpr ⟨i, hi⟩
  simp [Finset.card_erase_of_mem hi, Finset.mem_erase, hj]
  omega

/-- Moves whose two endpoints both satisfy the required cardinality floor. -/
def MoveAbove (E : Finset ℕ) (r : ℕ) (H J : Finset ℕ) : Prop :=
  Move E H J ∧ r ≤ H.card ∧ r ≤ J.card

/-- Reconfiguration that never falls below the specified cardinality. -/
def ReachableAbove (E : Finset ℕ) (r : ℕ) (H J : Finset ℕ) : Prop :=
  Relation.ReflTransGen (MoveAbove E r) H J

theorem reachableAbove_refl (E : Finset ℕ) (r : ℕ) (H : Finset ℕ)
    (_h : r ≤ H.card) : ReachableAbove E r H H :=
  Relation.ReflTransGen.refl

theorem reachableAbove_step {E H J : Finset ℕ} {r : ℕ}
    (h : MoveAbove E r H J) : ReachableAbove E r H J :=
  Relation.ReflTransGen.single h

theorem reachableAbove_trans {E H J K : Finset ℕ} {r : ℕ}
    (h₁ : ReachableAbove E r H J) (h₂ : ReachableAbove E r J K) :
    ReachableAbove E r H K :=
  Relation.ReflTransGen.trans h₁ h₂

private theorem move_target {E H J : Finset ℕ} (h : Move E H J) : Valid E J := by
  rcases h with ⟨i, hi, rfl, hv⟩ | ⟨i, hi, rfl, hv⟩ | ⟨i, j, hi, hj, rfl, hv⟩
  all_goals exact hv

private theorem independent_subset {H J : Finset ℕ} (h : Independent H) (hj : J ⊆ H) :
    Independent J := fun i hi hnext => h i (hj hi) (hj hnext)

private theorem independent_insert_min {a : ℕ} {H : Finset ℕ}
    (h : Independent H) (hlt : ∀ x ∈ H, a < x) (hn : a + 1 ∉ H) :
    Independent (insert a H) := by
  intro i hi hj
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact (Finset.mem_insert.mp hj).elim (by omega) hn
  · rcases Finset.mem_insert.mp hj with he | hmem
    · have := hlt i hi
      omega
    · exact h i hi hmem

private def withoutFirst (E : Finset ℕ) (a : ℕ) : Finset ℕ := (E.erase a).erase (a + 1)

private theorem no_first {E H : Finset ℕ} {a : ℕ} (h : H ⊆ withoutFirst E a) :
    a ∉ H := by
  intro hm
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h hm)).2).1 rfl

private theorem valid_with_first {E H : Finset ℕ} {a : ℕ} (ha : a ∈ E)
    (hm : ∀ x ∈ E, a ≤ x) (h : Valid (withoutFirst E a) H) : Valid E (insert a H) := by
  have hb : H ⊆ E := h.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hf := no_first h.1
  refine ⟨Finset.insert_subset ha hb, independent_insert_min h.2 (fun x hx => ?_) ?_⟩
  · have := hm x (hb hx)
    have hne : x ≠ a := fun he => hf (he ▸ hx)
    omega
  · intro hn
    exact (Finset.mem_erase.mp (h.1 hn)).1 rfl

private theorem withoutFirst_valid {E H : Finset ℕ} {a : ℕ} (h : Valid E H) (ha : a ∈ H) :
    Valid (withoutFirst E a) (H.erase a) := by
  refine ⟨?_, independent_subset h.2 (Finset.erase_subset _ _)⟩
  intro x hx
  have hxe := Finset.mem_erase.mp hx
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hxe.1, h.1 hxe.2⟩⟩
  intro he
  exact h.2 a ha (he ▸ hxe.2)

private theorem force_first {E H : Finset ℕ} {a r : ℕ} (ha : a ∈ E)
    (hm : ∀ x ∈ E, a ≤ x) (hH : Valid E H) (hcard : r ≤ H.card) :
    ∃ J, Valid E J ∧ a ∈ J ∧ r ≤ J.card ∧ ReachableAbove E r H J := by
  by_cases hh : a ∈ H
  · exact ⟨H, hH, hh, hcard, reachableAbove_refl _ _ _ hcard⟩
  have hlt : ∀ x ∈ H, a < x := by
    intro x hx
    have hle := hm x (hH.1 hx)
    have hne : x ≠ a := fun he => hh (he ▸ hx)
    omega
  by_cases hnext : a + 1 ∈ H
  · have hs := Finset.erase_subset (a + 1) H
    have hv : Valid E (insert a (H.erase (a + 1))) :=
      ⟨Finset.insert_subset ha (hs.trans hH.1),
       independent_insert_min (independent_subset hH.2 hs)
         (fun x hx => hlt x (hs hx)) (Finset.notMem_erase _ _)⟩
    have hstep : ExchangeMove E H (insert a (H.erase (a + 1))) :=
      ⟨a + 1, a, hnext, hh, rfl, hv⟩
    have hcard' : r ≤ (insert a (H.erase (a + 1))).card := by
      rw [exchange_move_card hstep]; exact hcard
    exact ⟨_, hv, Finset.mem_insert_self _ _, hcard',
      reachableAbove_step ⟨Or.inr (Or.inr hstep), hcard, hcard'⟩⟩
  · have hv : Valid E (insert a H) :=
      ⟨Finset.insert_subset ha hH.1, independent_insert_min hH.2 hlt hnext⟩
    have hstep : InsertMove E H (insert a H) := ⟨a, hh, rfl, hv⟩
    have hcard' : r ≤ (insert a H).card := by
      rw [← insert_move_card hstep]; omega
    exact ⟨_, hv, Finset.mem_insert_self _ _, hcard',
      reachableAbove_step ⟨Or.inl hstep, hcard, hcard'⟩⟩

private theorem lift_move {E H J : Finset ℕ} {a : ℕ} (ha : a ∈ E)
    (hm : ∀ x ∈ E, a ≤ x) (hH : Valid (withoutFirst E a) H)
    (h : Move (withoutFirst E a) H J) : Move E (insert a H) (insert a J) := by
  have hv := valid_with_first ha hm (move_target h)
  have hna := no_first hH.1
  rcases h with ⟨i, hi, rfl, _⟩ | ⟨i, hi, rfl, _⟩ | ⟨i, j, hi, hj, rfl, hn⟩
  · have hne : i ≠ a := by
      intro he; subst i
      have hJ : Valid (withoutFirst E a) (insert a H) :=
        move_target (Or.inl ⟨a, hi, rfl, by assumption⟩ : Move (withoutFirst E a) H (insert a H))
      exact no_first hJ.1 (Finset.mem_insert_self _ _)
    exact Or.inl ⟨i, by simp [hne, hi], Finset.insert_comm _ _ _, hv⟩
  · have hne : i ≠ a := fun he => hna (he ▸ hi)
    exact Or.inr (Or.inl ⟨i, Finset.mem_insert_of_mem hi,
      (Finset.erase_insert_of_ne hne.symm).symm, hv⟩)
  · have hi' : i ≠ a := fun he => hna (he ▸ hi)
    have hj' : j ≠ a := fun he => no_first hn.1 (he ▸ Finset.mem_insert_self j (H.erase i))
    refine Or.inr (Or.inr ⟨i, j, Finset.mem_insert_of_mem hi, by simp [hj', hj], ?_, hv⟩)
    rw [Finset.erase_insert_of_ne hi'.symm, Finset.insert_comm a j]

private theorem lift_path {E H J : Finset ℕ} {a r : ℕ} (ha : a ∈ E)
    (hm : ∀ x ∈ E, a ≤ x) (hH : Valid (withoutFirst E a) H)
    (h : ReachableAbove (withoutFirst E a) (r - 1) H J) :
    Valid (withoutFirst E a) J ∧ ReachableAbove E r (insert a H) (insert a J) := by
  unfold ReachableAbove at h
  induction h with
  | refl => exact ⟨hH, Relation.ReflTransGen.refl⟩
  | @tail I J _ hstep ih =>
    have hJ := move_target hstep.1
    refine ⟨hJ, reachableAbove_trans ih.2 (reachableAbove_step ⟨
      lift_move ha hm ih.1 hstep.1, ?_, ?_⟩)⟩
    · rw [Finset.card_insert_of_notMem (no_first ih.1.1)]
      have := hstep.2.1
      omega
    · rw [Finset.card_insert_of_notMem (no_first hJ.1)]
      have := hstep.2.2
      omega

/-- Reconfiguration to one canonical set never decreases the initial cardinality
floor. At the least permitted coordinate a single exchange is enough to make
the greedy choice permanent. -/
theorem exists_canonical (E : Finset ℕ) :
    ∃ G, Valid E G ∧ ∀ r H, Valid E H → r ≤ H.card → ReachableAbove E r H G := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : E.Nonempty
    · let a := E.min' he
      have ha : a ∈ E := Finset.min'_mem E he
      have hm : ∀ x ∈ E, a ≤ x := fun x hx => Finset.min'_le E x hx
      have hss : withoutFirst E a ⊂ E :=
        lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset ha)
      obtain ⟨G, hv, hg⟩ := ih (withoutFirst E a) hss
      refine ⟨insert a G, valid_with_first ha hm hv, ?_⟩
      intro r H hH hcard
      obtain ⟨J, hJ, hj, hjCard, hjReach⟩ := force_first ha hm hH hcard
      have hh : r - 1 ≤ (J.erase a).card := by
        rw [Finset.card_erase_of_mem hj]
        omega
      have hj' := withoutFirst_valid hJ hj
      have hl := (lift_path ha hm hj' (hg (r - 1) (J.erase a) hj' hh)).2
      rw [Finset.insert_erase hj] at hl
      exact reachableAbove_trans hjReach hl
    · have hz := Finset.not_nonempty_iff_eq_empty.mp he
      subst E
      refine ⟨∅, ⟨Finset.Subset.refl _, by simp [Independent]⟩, ?_⟩
      intro r H hH hcard
      have hh : H = ∅ := Finset.subset_empty.mp hH.1
      subst H
      exact reachableAbove_refl _ _ _ hcard


end DirectedPathMatching

-- Source module: PathAdmissible
namespace DirectedPathIPSSourceDegree.PathMonomial
open PathBoolean DirectedPathMatching

noncomputable section

variable {K : Type*} [Field K]

/-- A negative head other than the source must have a positive predecessor. -/
def Eligible (S H : Finset ℕ) : Prop :=
  H ⊆ S ∧ ∀ i ∈ H, i = 1 ∨ (1 < i ∧ i - 1 ∈ S \ H)

/-- These are the signed Boolean words obtainable at source degree at most `d`. -/
def Admissible (n d : ℕ) (S H : Finset ℕ) : Prop :=
  Eligible S H ∧ S.card ≤ d + (H.erase 1).card ∧ (H.Nonempty ∨ n ∈ S)

/-- The positions that may be matched by a genuine edge. The source is separate. -/
def edgeHeads (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun i => 1 < i ∧ i - 1 ∈ S)

theorem valid_erase_source {S H : Finset ℕ} (h : Eligible S H) :
    Valid (edgeHeads S) (H.erase 1) := by
  constructor
  · intro i hi
    have ht := Finset.mem_erase.mp hi
    obtain ⟨hp, hm⟩ := (h.2 i ht.2).resolve_left ht.1
    exact Finset.mem_filter.mpr ⟨h.1 ht.2, hp, (Finset.mem_sdiff.mp hm).1⟩
  · intro i hi hh
    have ht := Finset.mem_erase.mp hi
    have ht' := Finset.mem_erase.mp hh
    obtain ⟨_, hm⟩ := (h.2 (i + 1) ht'.2).resolve_left ht'.1
    exact (Finset.mem_sdiff.mp hm).2 (by simpa using ht.2)

theorem valid_real_heads {S H : Finset ℕ} (h : Valid (edgeHeads S) H) :
    Eligible S H ∧ 1 ∉ H := by
  constructor
  · refine ⟨fun i hi => (Finset.mem_filter.mp (h.1 hi)).1, ?_⟩
    intro i hi
    have hp := (Finset.mem_filter.mp (h.1 hi)).2
    refine Or.inr ⟨hp.1, Finset.mem_sdiff.mpr ⟨hp.2, ?_⟩⟩
    intro hh
    have hpi : (i - 1) + 1 = i := by omega
    exact h.2 (i - 1) hh (hpi ▸ hi)
  · intro h1
    have := (Finset.mem_filter.mp (h.1 h1)).2.1
    omega

private theorem erase_positive_tail {S H : Finset ℕ} {i : ℕ} (hi : i ∉ H)
    (h : Eligible S (insert i H)) : Eligible (S.erase i) H := by
  constructor
  · exact Finset.subset_erase.mpr ⟨(Finset.subset_insert _ _).trans h.1, hi⟩
  · intro j hj
    rcases h.2 j (Finset.mem_insert_of_mem hj) with he | ⟨hp, ht⟩
    · exact Or.inl he
    · have hm := Finset.mem_sdiff.mp ht
      have hneq : j - 1 ≠ i := fun h => hm.2 (Finset.mem_insert.mpr (Or.inl h))
      have hnot : j - 1 ∉ H := fun h => hm.2 (Finset.mem_insert_of_mem h)
      exact Or.inr ⟨hp, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hneq, hm.1⟩, hnot⟩⟩

/-- If two words differ by a head insertion, the difference is controlled
by a single admitted word on a proper subset. -/
private theorem eval_insert_eq {n d : ℕ} {S H : Finset ℕ} {i : ℕ}
    (L : Polynomial K →ₗ[K] K)
    (lower : ∀ T ⊂ S, ∀ J, Admissible n d T J → L (word T J) = 0)
    (hi : i ∉ H) (he : Eligible S (insert i H))
    (hc : S.card ≤ d + (H.erase 1).card + 1) (hn : H.Nonempty) :
    L (word S (insert i H)) = L (word S H) := by
  have hiS : i ∈ S := he.1 (Finset.mem_insert_self _ _)
  have hl : Admissible n d (S.erase i) H := by
    refine ⟨erase_positive_tail hi he, ?_, Or.inl hn⟩
    rw [Finset.card_erase_of_mem hiS]
    omega
  rw [word_insert_head hiS hi, map_sub, lower _ (Finset.erase_ssubset hiS) _ hl, sub_zero]

private theorem eval_move_eq {n d : ℕ} {S H J : Finset ℕ}
    (L : Polynomial K →ₗ[K] K)
    (lower : ∀ T ⊂ S, ∀ I, Admissible n d T I → L (word T I) = 0)
    (hs : d + 1 < S.card) (hH : Valid (edgeHeads S) H)
    (h : MoveAbove (edgeHeads S) (S.card - d) H J) :
    Valid (edgeHeads S) J ∧ L (word S H) = L (word S J) := by
  rcases h with ⟨hm, hcardH, hcardJ⟩
  have hnH := (valid_real_heads hH).2
  rcases hm with ⟨i, hi, rfl, hJ⟩ | ⟨i, hi, rfl, hJ⟩ | ⟨i, j, hi, hj, rfl, hJ⟩
  · refine ⟨hJ, (eval_insert_eq L lower hi (valid_real_heads hJ).1 ?_ ?_).symm⟩
    · rw [Finset.erase_eq_of_notMem hnH]; omega
    · apply Finset.card_pos.mp; omega
  · have he := Finset.insert_erase hi
    refine ⟨hJ, ?_⟩
    conv_lhs => rw [← he]
    apply eval_insert_eq L lower (Finset.notMem_erase _ _)
    · rw [he]; exact (valid_real_heads hH).1
    · rw [Finset.erase_eq_of_notMem (valid_real_heads hJ).2]; omega
    · apply Finset.card_pos.mp; omega
  · have he := Finset.insert_erase hi
    have hj' : j ∉ H.erase i := fun hm => hj ((Finset.mem_erase.mp hm).2)
    have hc : S.card ≤ d + ((H.erase i).erase 1).card + 1 := by
      rw [Finset.erase_eq_of_notMem (fun hm => hnH ((Finset.mem_erase.mp hm).2)),
        Finset.card_erase_of_mem hi]
      omega
    have hpos : (H.erase i).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hi]
      omega
    have hl := eval_insert_eq L lower (Finset.notMem_erase i H)
      (by rw [he]; exact (valid_real_heads hH).1) hc hpos
    rw [he] at hl
    exact ⟨hJ, hl.trans (eval_insert_eq L lower hj' (valid_real_heads hJ).1 hc hpos).symm⟩

private theorem eval_along_path {n d : ℕ} {S H J : Finset ℕ}
    (L : Polynomial K →ₗ[K] K)
    (lower : ∀ T ⊂ S, ∀ I, Admissible n d T I → L (word T I) = 0)
    (hs : d + 1 < S.card) (hH : Valid (edgeHeads S) H)
    (h : ReachableAbove (edgeHeads S) (S.card - d) H J) :
    Valid (edgeHeads S) J ∧ L (word S H) = L (word S J) := by
  unfold ReachableAbove at h
  induction h with
  | refl => exact ⟨hH, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hv, he⟩ := eval_move_eq L lower hs ih.1 hstep
    exact ⟨hv, ih.2.trans he⟩

private theorem eval_erase_source_eq {n d : ℕ} {S H : Finset ℕ}
    (L : Polynomial K →ₗ[K] K)
    (lower : ∀ T ⊂ S, ∀ I, Admissible n d T I → L (word T I) = 0)
    (hs : d + 1 < S.card) (hH : Admissible n d S H) :
    L (word S H) = L (word S (H.erase 1)) := by
  by_cases h1 : 1 ∈ H
  · have he := Finset.insert_erase h1
    conv_lhs => rw [← he]
    apply eval_insert_eq L lower (Finset.notMem_erase _ _)
    · rw [he]; exact hH.1
    · have := hH.2.1
      rw [Finset.erase_eq_of_notMem (Finset.notMem_erase _ _)]
      omega
    · apply Finset.card_pos.mp
      have := hH.2.1
      omega
  · rw [Finset.erase_eq_of_notMem h1]

/-- At high support, all admitted words with that support have the same
functional value once the lower supports vanish. -/
theorem eval_admissible_eq {n d : ℕ} {S H J : Finset ℕ}
    (L : Polynomial K →ₗ[K] K)
    (lower : ∀ T ⊂ S, ∀ I, Admissible n d T I → L (word T I) = 0)
    (hs : d + 1 < S.card) (hH : Admissible n d S H) (hJ : Admissible n d S J) :
    L (word S H) = L (word S J) := by
  obtain ⟨G, _, hg⟩ := exists_canonical (edgeHeads S)
  have hvH := valid_erase_source hH.1
  have hvJ := valid_erase_source hJ.1
  have hcH : S.card - d ≤ (H.erase 1).card := by have := hH.2.1; omega
  have hcJ : S.card - d ≤ (J.erase 1).card := by have := hJ.2.1; omega
  exact (eval_erase_source_eq L lower hs hH).trans
    ((eval_along_path L lower hs hvH (hg _ _ hvH hcH)).2.trans
    (((eval_along_path L lower hs hvJ (hg _ _ hvJ hcJ)).2.symm).trans
      (eval_erase_source_eq L lower hs hJ).symm))

/-- Up to support size `d + 1`, the original linear pebbling functional
already annihilates every admitted word. -/
theorem small_support_annihilate {n d : ℕ} {S H : Finset ℕ}
    (hn : 2 ^ (d + 1) - 2 ≤ n) (hs : S.card ≤ d + 1)
    (hH : Admissible n d S H) : linearDual (d + 1) (word S H : Polynomial K) = 0 := by
  classical
  by_cases hex : (H.erase 1).Nonempty
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨hp, ht⟩ := (hH.1.2 i (Finset.mem_erase.mp hi).2).resolve_left
      (Finset.mem_erase.mp hi).1
    exact linearDual_word_edge hH.1.1 (Finset.mem_erase.mp hi).2 hp ht hs
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hex
    have hd : S.card ≤ d := by simpa [hz] using hH.2.1
    rcases hH.2.2 with ⟨i, hi⟩ | hN
    · have hi1 : i = 1 := by
        by_contra hne
        have hi' := Finset.mem_erase.mpr ⟨hne, hi⟩
        rw [hz] at hi'
        exact Finset.notMem_empty _ hi'
      subst i
      have he : H = {1} := by
        ext i
        constructor
        · intro hm
          apply Finset.mem_singleton.mpr
          by_contra hne
          have hi' := Finset.mem_erase.mpr ⟨hne, hm⟩
          rw [hz] at hi'
          exact Finset.notMem_empty _ hi'
        · intro he; simpa [Finset.mem_singleton.mp he] using hi
      rw [he]
      exact linearDual_word_source (hH.1.1 hi) hd
    · by_cases h1 : 1 ∈ H
      · have hne : H.Nonempty := ⟨1, h1⟩
        have he : H = {1} := by
          rw [← Finset.insert_erase h1, hz]
          rfl
        rw [he]
        exact linearDual_word_source (hH.1.1 h1) hd
      · have he := (Finset.erase_eq_of_notMem h1).symm.trans hz
        rw [he, word_empty]
        exact linearDual_monomial_sink hn hN hd

end
end DirectedPathIPSSourceDegree.PathMonomial

-- Source module: PathNonlinearDual
namespace DirectedPathIPSSourceDegree.PathMonomial
open PathBoolean

noncomputable section
open scoped BigOperators

variable {K : Type*} [Field K]

private theorem mem_proper_powerset {S T : Finset ℕ} :
    T ∈ S.powerset.erase S ↔ T ⊂ S := by
  rw [Finset.mem_erase, Finset.mem_powerset, Finset.ssubset_iff_subset_ne, and_comm]

private def extendWeight (K : Type*) [Field K] (n d : ℕ)
    (S : Finset ℕ) (lower : ∀ T ⊂ S, K) : K := by
  classical
  exact if S.card ≤ d + 1 then linearDual (d + 1) (monomial S) else
    if he : ∃ H, Admissible n d S H then
      -∑ T ∈ S.powerset.erase S,
        (word S (Classical.choose he) : Polynomial K).coeff ⟨T⟩ *
          (if ht : T ⊂ S then lower T ht else 0)
    else 0

/-- Extend the pebbling weights in increasing support order. Each new
coefficient can cancel one monic admitted word on that support. -/
def nonlinearWeight (K : Type*) [Field K] (n d : ℕ) : Finset ℕ → K :=
  Finset.strongInduction (extendWeight K n d)

private theorem nonlinearWeight_eq (n d : ℕ) (S : Finset ℕ) :
    nonlinearWeight K n d S = extendWeight K n d S (fun T _ => nonlinearWeight K n d T) :=
  Finset.strongInduction_eq (extendWeight K n d) S

private theorem nonlinearWeight_small (n d : ℕ) {S : Finset ℕ} (hs : S.card ≤ d + 1) :
    nonlinearWeight K n d S = linearDual (d + 1) (monomial S) := by
  rw [nonlinearWeight_eq]
  unfold extendWeight
  rw [if_pos hs]

private theorem nonlinearWeight_chosen {n d : ℕ} {S : Finset ℕ} (hs : d + 1 < S.card)
    (he : ∃ H, Admissible n d S H) :
    nonlinearWeight K n d S = -∑ T ∈ S.powerset.erase S,
      (word S (Classical.choose he) : Polynomial K).coeff ⟨T⟩ * nonlinearWeight K n d T := by
  rw [nonlinearWeight_eq]
  unfold extendWeight
  rw [if_neg (by omega), dif_pos he]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  rw [dif_pos (mem_proper_powerset.mp hT)]

/-- The linear functional on the squarefree quotient for degree budget `d`. -/
def nonlinearDual (K : Type*) [Field K] (n d : ℕ) : Polynomial K →ₗ[K] K :=
  evaluateWeight (nonlinearWeight K n d)

@[simp] theorem nonlinearDual_one (n d : ℕ) : nonlinearDual K n d 1 = 1 := by
  rw [← monomial_empty, nonlinearDual, evaluateWeight_monomial,
    nonlinearWeight_small n d (by simp), monomial_empty, linearDual_one]

private theorem chosen_word_zero {n d : ℕ} {S : Finset ℕ} (hs : d + 1 < S.card)
    (he : ∃ H, Admissible n d S H) :
    nonlinearDual K n d (word S (Classical.choose he)) = 0 := by
  classical
  let p : Polynomial K := word S (Classical.choose he)
  have hc := word_coeff_properties (K := K) (Classical.choose_spec he).1.1
  have hmem : ∀ t ∈ p.coeff.support, t.vars ∈ S.powerset :=
    fun t ht => Finset.mem_powerset.mpr (hc.1 t ht)
  unfold nonlinearDual
  change evaluateWeight (nonlinearWeight K n d) p = 0
  rw [evaluateWeight_eq_sum _ _ _ hmem, ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self S)]
  change (∑ T ∈ S.powerset.erase S, p.coeff ⟨T⟩ * nonlinearWeight K n d T) +
    p.coeff ⟨S⟩ * nonlinearWeight K n d S = 0
  rw [show p.coeff ⟨S⟩ = 1 from hc.2, one_mul, nonlinearWeight_chosen hs he]
  exact add_neg_cancel _

/-- All degree-allowed words with at least one original placeholder vanish,
including words that came from products of many placeholders. -/
theorem nonlinearDual_word_zero {n d : ℕ} (hn : 2 ^ (d + 1) - 2 ≤ n)
    {S H : Finset ℕ} (hH : Admissible n d S H) : nonlinearDual K n d (word S H) = 0 := by
  revert H
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro H hH
    by_cases hs : S.card ≤ d + 1
    · have hc := (word_coeff_properties (K := K) hH.1.1).1
      unfold nonlinearDual
      calc
        evaluateWeight (nonlinearWeight K n d) (word S H) =
          evaluateWeight (fun s => linearDual (d + 1) (monomial s)) (word S H) :=
            evaluateWeight_agrees _ _ _ (fun t ht => nonlinearWeight_small n d
              ((Finset.card_le_card (hc t ht)).trans hs))
        _ = 0 := by
          rw [evaluateWeight_of_linearMap]
          exact small_support_annihilate hn hs hH
    · have ht : d + 1 < S.card := by omega
      have he : ∃ J, Admissible n d S J := ⟨H, hH⟩
      exact (eval_admissible_eq (nonlinearDual K n d) ih ht hH
        (Classical.choose_spec he)).trans (chosen_word_zero ht he)

end
end DirectedPathIPSSourceDegree.PathMonomial

-- Source module: PathLower
namespace DirectedPathIPSSourceDegree.PathMonomial
open PathBoolean

noncomputable section
open scoped BigOperators

variable {K : Type*} [Field K]

private def inputOnly {n : ℕ} : Var n → Polynomial K
  | .input i => variableAt (i.val + 1)
  | _ => 0

private def zeroImage (K : Type*) [Field K] (n : ℕ) : Poly K n →+* Polynomial K :=
  MvPolynomial.eval₂Hom (algebraMap K (Polynomial K)) inputOnly

private def fullImage (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) :
    Poly K n →+* Polynomial K :=
  MvPolynomial.eval₂Hom (algebraMap K (Polynomial K)) (imageVar hn)

private theorem full_image_comp {n : ℕ} (hn : 0 < n) :
    (zeroImage K n).comp (MvPolynomial.eval₂Hom MvPolynomial.C (inputSubstitution hn)) =
      fullImage K hn := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [zeroImage, fullImage]
  · intro x
    have hp : n - 1 + 1 = n := by omega
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', fullImage]
    cases x <;> simp [inputSubstitution, sourceConstraint, edgeConstraint, sinkConstraint,
      booleanConstraint, inputX, zeroImage, inputOnly, imageVar, hp, variableAt_square]

private theorem zero_image_comp (n : ℕ) :
    (zeroImage K n).comp (MvPolynomial.eval₂Hom MvPolynomial.C zeroPlaceholderSubstitution) =
      zeroImage K n := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [zeroImage]
  · intro x
    cases x <;> simp [zeroImage, zeroPlaceholderSubstitution, inputX, inputOnly]

private theorem images_of_refutation {n : ℕ} {hn : 0 < n} {C : Poly K n}
    (h : IsRefutation hn C) : fullImage K hn C = 1 ∧ zeroImage K n C = 0 := by
  have hp := congrArg (zeroImage K n) h.2
  change ((zeroImage K n).comp (MvPolynomial.eval₂Hom MvPolynomial.C (inputSubstitution hn))) C =
    zeroImage K n 1 at hp
  rw [full_image_comp, map_one] at hp
  have hz := congrArg (zeroImage K n) h.1
  change ((zeroImage K n).comp (MvPolynomial.eval₂Hom MvPolynomial.C zeroPlaceholderSubstitution)) C =
    zeroImage K n 0 at hz
  rw [zero_image_comp, map_zero] at hz
  exact ⟨hp, hz⟩

private def exponentList {n : ℕ} (e : Var n →₀ ℕ) : List (Var n) :=
  e.support.toList.flatMap (fun i => List.replicate (e i) i)

private theorem exponentList_length {n : ℕ} (e : Var n →₀ ℕ) :
    (exponentList e).length = e.sum (fun _ k => k) := by
  simpa only [exponentList, List.length_flatMap, List.length_replicate, Finsupp.sum] using
    (Finset.sum_map_toList e.support (fun i => e i))

private theorem exponentList_mem {n : ℕ} (e : Var n →₀ ℕ) {i : Var n} (hi : i ∈ e.support) :
    i ∈ exponentList e :=
  List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hi,
    List.mem_replicate.mpr ⟨Finsupp.mem_support_iff.mp hi, rfl⟩⟩

private theorem exponentList_prod {n : ℕ} {M : Type*} [CommMonoid M]
    (e : Var n →₀ ℕ) (f : Var n → M) :
    ((exponentList e).map f).prod = e.prod (fun i k => f i ^ k) := by
  rw [exponentList, List.map_flatMap, List.flatMap_def, List.prod_flatten]
  simp only [List.map_replicate, List.map_map, Function.comp_apply, List.prod_replicate,
    Finset.prod_map_toList, Finsupp.prod]

private def isPlaceholder {n : ℕ} : Var n → Prop
  | .input _ => False
  | _ => True

private theorem inputOnly_placeholder {n : ℕ} {x : Var n} (h : isPlaceholder x) :
    (inputOnly x : Polynomial K) = 0 := by
  cases x <;> simp [isPlaceholder, inputOnly] at h ⊢

private theorem inputOnly_eq_full {n : ℕ} (hn : 0 < n) {x : Var n} (h : ¬isPlaceholder x) :
    (inputOnly x : Polynomial K) = imageVar hn x := by
  cases x <;> simp [isPlaceholder, inputOnly, imageVar] at h ⊢

/-- A list normalization step gives an admitted word (unless it vanishes). -/
theorem annihilate_normalized_list {n d : ℕ} {hn : 0 < n} {xs : List (Var n)}
    (hb : 2 ^ (d + 1) - 2 ≤ n) (hd : xs.length ≤ d)
    (h : ((xs.map (imageVar (K := K) hn)).prod = 0) ∨ ∃ c : K, ∃ S H : Finset ℕ,
      ((xs.map (imageVar (K := K) hn)).prod = c • word (K := K) S H) ∧
      Eligible S H ∧ S.card - (H.erase 1).card ≤ xs.length ∧ (H.Nonempty ∨ n ∈ S)) :
    nonlinearDual K n d ((xs.map (imageVar hn)).prod) = 0 := by
  rcases h with h0 | ⟨c, S, H, he, hE, hc, hh⟩
  · rw [h0, map_zero]
  · have hAdm : Admissible n d S H := ⟨hE, by omega, hh⟩
    rw [he, map_smul, nonlinearDual_word_zero hb hAdm, smul_zero]

/-- Project to squarefree variables without limiting how the source
certificate depends on its placeholders. -/
theorem lower_from_list_normalization {n : ℕ} (hn : 0 < n) (C : Poly K n)
    (hC : IsRefutation hn C)
    (normalize : ∀ xs : List (Var n),
      (∃ v ∈ xs, match v with | .input _ => False | _ => True) →
      ((xs.map (imageVar (K := K) hn)).prod = 0) ∨ ∃ c : K, ∃ S H : Finset ℕ,
        ((xs.map (imageVar (K := K) hn)).prod = c • word (K := K) S H) ∧
        Eligible S H ∧ S.card - (H.erase 1).card ≤ xs.length ∧ (H.Nonempty ∨ n ∈ S)) :
    targetDegree n ≤ C.totalDegree := by
  classical
  by_contra! hsmall
  let d := C.totalDegree
  have hp : 2 ^ (d + 1) ≤ n + 2 :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mp (by
      unfold targetDegree at hsmall
      dsimp [d]
      omega)
  have hb : 2 ^ (d + 1) - 2 ≤ n := by omega
  let L := nonlinearDual K n d
  let A := fullImage K hn
  let B := zeroImage K n
  have hexp : A C - B C = ∑ e ∈ C.support,
      (A (MvPolynomial.monomial e (C.coeff e)) - B (MvPolynomial.monomial e (C.coeff e))) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, ← C.as_sum]
  have hz : L (A C - B C) = 0 := by
    rw [hexp, map_sum]
    apply Finset.sum_eq_zero
    intro e he
    by_cases hw : ∃ v ∈ e.support, isPlaceholder v
    · obtain ⟨v, hv, hV⟩ := hw
      let xs := exponentList e
      have hmem : v ∈ xs := exponentList_mem e hv
      have hd : xs.length ≤ d := by
        rw [exponentList_length]
        exact MvPolynomial.le_totalDegree he
      have hZ : (xs.map (inputOnly : Var n → Polynomial K)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨v, hmem, inputOnly_placeholder hV⟩)
      have hD : L (xs.map (imageVar (K := K) hn)).prod = 0 :=
        annihilate_normalized_list hb hd (normalize xs ⟨v, hmem, hV⟩)
      dsimp [A, B, fullImage, zeroImage]
      rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial,
        ← exponentList_prod, ← exponentList_prod]
      change L (algebraMap K (Polynomial K) (C.coeff e) * (xs.map (imageVar hn)).prod -
        algebraMap K (Polynomial K) (C.coeff e) * (xs.map inputOnly).prod) = 0
      rw [hZ, mul_zero, sub_zero, ← Algebra.smul_def, map_smul, hD, smul_zero]
    · have hP : e.prod (fun v k => (imageVar (K := K) hn v) ^ k) =
          e.prod (fun v k => (inputOnly v : Polynomial K) ^ k) := by
        unfold Finsupp.prod
        apply Finset.prod_congr rfl
        intro v hv
        change (imageVar (K := K) hn v) ^ e v = (inputOnly v : Polynomial K) ^ e v
        rw [inputOnly_eq_full hn (fun h => hw ⟨v, hv, h⟩)]
      dsimp [A, B, fullImage, zeroImage]
      rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial, hP, sub_self, map_zero]
  obtain ⟨hA, hB⟩ := images_of_refutation hC
  change A C = 1 at hA
  change B C = 0 at hB
  rw [hA, hB, sub_zero] at hz
  have hone : L 1 = 1 := nonlinearDual_one n d
  exact one_ne_zero (hone.symm.trans hz)

end
end DirectedPathIPSSourceDegree.PathMonomial

-- Source module: PathComplete
namespace DirectedPathIPSSourceDegree

open PathMonomial

/-- The lower bound ranges over all source polynomials, not just polynomials
linear in the constraint placeholders. -/
theorem unrestricted_source_degree_lower {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) (C : Poly K n) (hC : IsRefutation hn C) :
    targetDegree n ≤ C.totalDegree := by
  apply lower_from_list_normalization hn C hC
  intro xs hxs
  have hx : hasNonInput xs := by
    obtain ⟨x, hm, hp⟩ := hxs
    refine ⟨x, hm, ?_⟩
    cases x <;> exact hp
  obtain ⟨c, S, H, hzero | ⟨he, hsub, hprev, hcost, hsource⟩⟩ :=
    normalize_image_list (K := K) hn xs hx
  · exact Or.inl hzero
  · exact Or.inr ⟨c, S, H, he, ⟨hsub, hprev⟩, hcost, hsource⟩

end DirectedPathIPSSourceDegree

theorem solution : DirectedPathIPSSourceDegree.MainTheorem :=
  DirectedPathIPSSourceDegree.main_of_unrestricted_lower
    (fun _ _ _ hn C hC => DirectedPathIPSSourceDegree.unrestricted_source_degree_lower hn C hC)
    (fun _ _ _ hn C hC => DirectedPathIPSSourceDegree.unrestricted_source_degree_lower hn C hC)



#print axioms solution
