-- Prove2me | Definitions.hex_81.hex_37.Def_CoupledMinMaxHardness_RedCirc
-- name    : CoupledMinMaxHardness_RedCirc
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T03:50:08.034859+00:00
-- url     : https://prove2.me/theorems/81377a34-ac82-5848-8989-163accca3203
-- title:
--   Affine and bilinear circuit builders
-- statement:
--   Circuit builders for the reductions of Bernasconi, Castiglioni, Celli and Farina (arXiv:2411.03248v3), in the algebraic-circuit model of Appendix A (p. 24).
--
--   1. **Affine circuits.** For a number of inputs $n$, a number of outputs $m$, rational coefficients $M_{k\ell}$ and constants $c_k$, the circuit `affCirc n m M c` has $n$ input gates, and for each output $k<m$ a block consisting of one constant gate and $n$ pairs (scaling gate, addition gate). Its $k$-th output computes
--   $$
--   x \mapsto c_k + \sum_{\ell<n} M_{k\ell}\, x_\ell .
--   $$
--   It contains no multiplication gate, so it is a valid well-behaved circuit with $n$ inputs and $m$ outputs.
--
--   2. **Bilinear circuits.** The circuit `dotCirc n m M₁ c₁ M₂ c₂` stacks two affine maps, multiplies them coordinatewise and adds the products. Its single output computes
--   $$
--   x \mapsto \sum_{i<m} \Big(c_{1,i} + \sum_{\ell<n} M_{1,i\ell}\, x_\ell\Big)\Big(c_{2,i} + \sum_{\ell<n} M_{2,i\ell}\, x_\ell\Big).
--   $$
--   Every path to the output contains at most one multiplication gate, so the circuit is valid and well-behaved, with $n$ inputs and one output.
--
--   The library also provides helper identities for the circuit inputs `joinInput` (the pair $(x,y)$) and `vecInput`, a zero extension of rational matrices, and $2\times 2$ block matrices. With these, the circuits for $f(x,y)=x^\top(Dy+c)$, $\nabla f$, $(x-y)^\top(Dx+c)$ and the operator $F(u,w)=(Dw+c,\,-D^\top u)$ used in the reductions of Sections 3 and 4 and Appendix E can be evaluated in closed form.
--
--   **Formalization Note.** Circuit values are computed by the published `CoupledMinMaxHardness.ACircuit.eval`. Validity is `ACircuit.Valid`: well-formed gates, the right number of outputs, and multiplication depth bounded by $\log_2$ of the circuit size.
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Appendix A p. 24 (algebraic circuits); circuits of the reductions in Sections 3-4 and Appendix E

import Mathlib
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness.Circ

open CoupledMinMaxHardness
open scoped Matrix

/-! Circuit builders for the reductions of arXiv:2411.03248v3: affine circuits `x ↦ c + M x`
and the bilinear circuit `x ↦ ∑ᵢ (c₁ + M₁ x)ᵢ (c₂ + M₂ x)ᵢ`, with their exact values and their
validity (well-behaved circuits in the sense of Appendix A, p. 24). -/

/-! ### Generic gate-list runs -/

/-- Run a gate-wise computation that appends one entry per gate (`ACircuit.values` and
`ACircuit.mulDepths` are instances). -/
def runF {α : Type} (F : List α → Gate → α) (init : List α) (gs : List Gate) : List α :=
  gs.foldl (fun l g => l ++ [F l g]) init

theorem values_eq (C : ACircuit) (x : ℕ → ℝ) :
    C.values x = runF (fun vals g => g.eval x vals) [] C.gates := rfl

theorem mulDepths_eq (C : ACircuit) :
    C.mulDepths = runF (fun p g => g.mulDepth p) [] C.gates := rfl

theorem runF_nil {α : Type} (F : List α → Gate → α) (init : List α) : runF F init [] = init := rfl

theorem runF_cons {α : Type} (F : List α → Gate → α) (init : List α) (g : Gate) (gs : List Gate) :
    runF F init (g :: gs) = runF F (init ++ [F init g]) gs := rfl

theorem runF_append {α : Type} (F : List α → Gate → α) (init : List α) (gs hs : List Gate) :
    runF F init (gs ++ hs) = runF F (runF F init gs) hs := by
  simp [runF, List.foldl_append]

theorem runF_singleton {α : Type} (F : List α → Gate → α) (init : List α) (g : Gate) :
    runF F init [g] = init ++ [F init g] := rfl

theorem runF_length {α : Type} (F : List α → Gate → α) (init : List α) (gs : List Gate) :
    (runF F init gs).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [runF]
  | cons g gs ih => rw [runF_cons, ih]; simp; omega

theorem runF_prefix {α : Type} (F : List α → Gate → α) (init : List α) (gs : List Gate) :
    ∃ t, runF F init gs = init ++ t := by
  induction gs generalizing init with
  | nil => exact ⟨[], by simp [runF]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (init ++ [F init g])
    exact ⟨[F init g] ++ t, by rw [runF_cons, ht, List.append_assoc]⟩

theorem getD_append_left {α : Type} (l t : List α) (j : ℕ) (d : α) (hj : j < l.length) :
    (l ++ t).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem getD_append_single {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

theorem runF_getD_lt {α : Type} (F : List α → Gate → α) (init : List α) (gs : List Gate)
    (j : ℕ) (d : α) (hj : j < init.length) : (runF F init gs).getD j d = init.getD j d := by
  obtain ⟨t, ht⟩ := runF_prefix F init gs
  rw [ht, getD_append_left _ _ _ _ hj]

/-! ### Well-formedness of gate lists -/

/-- Every gate `gs[j]`, sitting at position `N + j` of the circuit, reads inputs `< ins` and
earlier gates only. -/
def WFFrom (ins N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (h : j < gs.length), (gs[j]).WF ins (N + j)

theorem WFFrom_nil (ins N : ℕ) : WFFrom ins N [] := fun j h => by simp at h

theorem WFFrom_append (ins N : ℕ) (gs hs : List Gate) (h1 : WFFrom ins N gs)
    (h2 : WFFrom ins (N + gs.length) hs) : WFFrom ins N (gs ++ hs) := by
  intro j hj
  by_cases hlt : j < gs.length
  · rw [List.getElem_append_left hlt]; exact h1 j hlt
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - gs.length) (by simp at hj; omega)
    rwa [show N + gs.length + (j - gs.length) = N + j by omega] at this

theorem WFFrom_singleton (ins N : ℕ) (g : Gate) (h : g.WF ins N) : WFFrom ins N [g] := by
  intro j hj
  simp at hj
  subst hj
  simpa using h

theorem WFFrom_cons (ins N : ℕ) (g : Gate) (gs : List Gate) (h : g.WF ins N)
    (h2 : WFFrom ins (N + 1) gs) : WFFrom ins N (g :: gs) := by
  have := WFFrom_append ins N [g] gs (WFFrom_singleton ins N g h) (by simpa using h2)
  simpa using this

theorem wf_of_WFFrom (C : ACircuit) (ins : ℕ) (h : WFFrom ins 0 C.gates) :
    ∀ j : Fin C.gates.length, (C.gates.get j).WF ins j.val := by
  intro j
  have := h j.val j.isLt
  simpa using this

/-! ### Multiplication depth -/

theorem getD_snoc_le (l : List ℕ) (a b : ℕ) (hl : ∀ j, l.getD j 0 ≤ b) (ha : a ≤ b) :
    ∀ j, (l ++ [a]).getD j 0 ≤ b := by
  intro j
  rcases lt_trichotomy j l.length with h | h | h
  · rw [getD_append_left _ _ _ _ h]; exact hl j
  · subst h; rw [getD_append_single]; exact ha
  · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _

/-- The gate is not a multiplication `∗`. -/
def NoMul : Gate → Prop
  | .mul _ _ => False
  | _ => True

/-- Running `mulDepth` over gates without multiplication keeps every entry bounded by `b`. -/
theorem runF_mulDepth_le (b : ℕ) (init : List ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, NoMul g)
    (hi : ∀ j, init.getD j 0 ≤ b) : ∀ j, (runF (fun p g => g.mulDepth p) init gs).getD j 0 ≤ b := by
  induction gs generalizing init with
  | nil => simpa [runF] using hi
  | cons g gs ih =>
    rw [runF_cons]
    apply ih _ (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    have hng := hg g (List.mem_cons_self ..)
    have hgle : g.mulDepth init ≤ b := by
      cases g <;> simp_all [Gate.mulDepth, NoMul]
    exact getD_snoc_le init _ b hi hgle

theorem encNat_length_pos (n : ℕ) : 1 ≤ (encNat n).length := by
  simp [encNat]

theorem two_le_encCircuit_length (C : ACircuit) : 2 ≤ (encCircuit C).length := by
  have h1 := encNat_length_pos C.gates.length
  have h2 := encNat_length_pos C.outputs.length
  simp only [encCircuit, encList, List.length_append]
  omega

theorem encCircuit_length_pos (C : ACircuit) : 1 ≤ (encCircuit C).length :=
  le_trans (by norm_num) (two_le_encCircuit_length C)

/-! ### Values of a run -/

/-- Appending one gate to a value list. -/
theorem runF_values_snoc (x : ℕ → ℝ) (vals : List ℝ) (gs : List Gate) (g : Gate) :
    runF (fun v g => g.eval x v) vals (gs ++ [g]) =
      runF (fun v g => g.eval x v) vals gs ++
        [g.eval x (runF (fun v g => g.eval x v) vals gs)] := by
  rw [runF_append, runF_singleton]

/-! ### Affine circuits -/

/-- Gates accumulating `∑_{l<t} q l · x_l` on top of a constant at position `N`: the pair for
`l` is `scale (q l) l` (position `N + 2l + 1`) and `add (N + 2l) (N + 2l + 1)` (position
`N + 2l + 2`). -/
def affSteps (q : ℕ → ℚ) (N : ℕ) : ℕ → List Gate
  | 0 => []
  | t + 1 => affSteps q N t ++ [Gate.scale (q t) t, Gate.add (N + 2 * t) (N + 2 * t + 1)]

/-- The block computing `c + ∑_{l<ins} q l · x_l` at position `N + 2 ins`. -/
def affBlock (ins : ℕ) (q : ℕ → ℚ) (c : ℚ) (N : ℕ) : List Gate :=
  Gate.const c :: affSteps q N ins

/-- Position of the first gate of block `k` of an affine circuit. -/
def affBase (ins k : ℕ) : ℕ := ins + k * (2 * ins + 1)

/-- Gates of an affine circuit with `k` output blocks: the `ins` input gates, then blocks. -/
def affGates (ins : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) : ℕ → List Gate
  | 0 => (List.range ins).map Gate.input
  | k + 1 => affGates ins M c k ++ affBlock ins (M k) (c k) (affBase ins k)

/-- Position of output `k` of an affine circuit. -/
def affOut (ins k : ℕ) : ℕ := affBase ins k + 2 * ins

/-- **The affine circuit** with `ins` inputs and `m` outputs, output `k` computing
`c k + ∑_{l<ins} M k l · x_l`. -/
def affCirc (ins m : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) : ACircuit where
  gates := affGates ins M c m
  outputs := (List.range m).map (affOut ins)

theorem affSteps_length (q : ℕ → ℚ) (N t : ℕ) : (affSteps q N t).length = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [affSteps, ih]; ring

theorem affBase_succ (ins k : ℕ) : affBase ins (k + 1) = affBase ins k + (2 * ins + 1) := by
  simp [affBase]; ring

theorem affOut_lt_affBase (ins k k' : ℕ) (h : k' < k) : affOut ins k' < affBase ins k := by
  have h1 : (k' + 1) * (2 * ins + 1) ≤ k * (2 * ins + 1) := Nat.mul_le_mul_right _ h
  simp only [affOut, affBase]
  nlinarith

theorem affGates_length (ins : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) (k : ℕ) :
    (affGates ins M c k).length = affBase ins k := by
  induction k with
  | zero => simp [affGates, affBase]
  | succ k ih =>
    simp only [affGates, affBlock, List.length_append, List.length_cons, affSteps_length, ih,
      affBase_succ]

theorem runF_inputs (x : ℕ → ℝ) (n : ℕ) :
    runF (fun v g => g.eval x v) [] ((List.range n).map Gate.input) = (List.range n).map x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, runF_append, ih, List.map_singleton, runF_singleton]
    simp [Gate.eval]

theorem getD_map_range (x : ℕ → ℝ) (n l : ℕ) (hl : l < n) :
    ((List.range n).map x).getD l 0 = x l := by
  simp [List.getD_eq_getElem?_getD, hl]

theorem affSteps_run (x : ℕ → ℝ) (q : ℕ → ℚ) (c : ℚ) (N ins : ℕ) (vals : List ℝ)
    (hlen : vals.length = N) (hx : ∀ l < ins, vals.getD l 0 = x l) (hN : ins ≤ N) :
    ∀ t ≤ ins, (runF (fun v g => g.eval x v) vals (Gate.const c :: affSteps q N t)).length =
        N + 1 + 2 * t ∧
      (runF (fun v g => g.eval x v) vals (Gate.const c :: affSteps q N t)).getD (N + 2 * t) 0 =
        (c : ℝ) + ∑ l ∈ Finset.range t, (q l : ℝ) * x l := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [affSteps, runF_singleton, List.length_append, hlen, List.length_singleton]
    refine ⟨by simp, ?_⟩
    have := getD_append_single vals (Gate.eval x vals (Gate.const c)) 0
    rw [hlen] at this
    simpa [Gate.eval] using this
  | succ t ih =>
    intro ht
    obtain ⟨hl, hv⟩ := ih (by omega)
    have hcons : Gate.const c :: affSteps q N (t + 1) =
        (Gate.const c :: affSteps q N t) ++ [Gate.scale (q t) t] ++
          [Gate.add (N + 2 * t) (N + 2 * t + 1)] := by
      simp [affSteps]
    rw [hcons, runF_append, runF_append, runF_singleton, runF_singleton]
    set R := runF (fun v g => g.eval x v) vals (Gate.const c :: affSteps q N t) with hR
    have hRt : R.getD t 0 = x t := by
      rw [hR, runF_getD_lt _ _ _ _ _ (by omega)]
      exact hx t (by omega)
    set R1 := R ++ [Gate.eval x R (Gate.scale (q t) t)] with hR1
    have hR1len : R1.length = N + 2 * t + 2 := by simp [hR1, hl]; omega
    have hR1a : R1.getD (N + 2 * t) 0 = R.getD (N + 2 * t) 0 :=
      getD_append_left _ _ _ _ (by omega)
    have hR1b : R1.getD (N + 2 * t + 1) 0 = (q t : ℝ) * x t := by
      have := getD_append_single R (Gate.eval x R (Gate.scale (q t) t)) 0
      rw [hl, show N + 1 + 2 * t = N + 2 * t + 1 by ring] at this
      rw [hR1, this]
      simp only [Gate.eval, hRt]
    refine ⟨by simp [hR1len]; ring, ?_⟩
    have := getD_append_single R1 (Gate.eval x R1 (Gate.add (N + 2 * t) (N + 2 * t + 1))) 0
    rw [hR1len, show N + 2 * t + 2 = N + 2 * (t + 1) by ring] at this
    rw [this]
    simp only [Gate.eval]
    rw [hR1a, hR1b, hv, Finset.sum_range_succ]
    ring

/-- Values of the affine gate lists. -/
theorem affGates_run (x : ℕ → ℝ) (ins : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) (k : ℕ) :
    (runF (fun v g => g.eval x v) [] (affGates ins M c k)).length = affBase ins k ∧
    (∀ l < ins, (runF (fun v g => g.eval x v) [] (affGates ins M c k)).getD l 0 = x l) ∧
    ∀ k' < k, (runF (fun v g => g.eval x v) [] (affGates ins M c k)).getD (affOut ins k') 0 =
      (c k' : ℝ) + ∑ l ∈ Finset.range ins, (M k' l : ℝ) * x l := by
  induction k with
  | zero =>
    refine ⟨by simp [affGates, runF_inputs, affBase], fun l hl => ?_, fun k' hk' => by omega⟩
    simp only [affGates, runF_inputs]
    exact getD_map_range x ins l hl
  | succ k ih =>
    obtain ⟨hl, hx, hv⟩ := ih
    simp only [affGates, affBlock]
    rw [runF_append]
    have hbase : ins ≤ affBase ins k := by simp [affBase]
    obtain ⟨hl2, hv2⟩ := affSteps_run x (M k) (c k) (affBase ins k) ins _ hl hx hbase ins le_rfl
    refine ⟨by rw [hl2, affBase_succ]; ring, fun l hlt => ?_, fun k' hk' => ?_⟩
    · rw [runF_getD_lt _ _ _ _ _ (by omega)]; exact hx l hlt
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | h
      · rw [runF_getD_lt _ _ _ _ _ (by rw [hl]; exact affOut_lt_affBase ins k k' h)]
        exact hv k' h
      · subst h
        rw [show affOut ins k' = affBase ins k' + 2 * ins from rfl, hv2]

theorem affCirc_eval (ins m : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) (x : ℕ → ℝ) (k : ℕ) (hk : k < m) :
    (affCirc ins m M c).eval x k = (c k : ℝ) + ∑ l ∈ Finset.range ins, (M k l : ℝ) * x l := by
  have hout : (affCirc ins m M c).outputs.getD k 0 = affOut ins k := by
    simp [affCirc, List.getD_eq_getElem?_getD, hk]
  rw [ACircuit.eval, hout, values_eq]
  exact (affGates_run x ins M c m).2.2 k hk

theorem affGates_noMul (ins : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) (k : ℕ) :
    ∀ g ∈ affGates ins M c k, NoMul g := by
  have hs : ∀ (q : ℕ → ℚ) (N t : ℕ), ∀ g ∈ affSteps q N t, NoMul g := by
    intro q N t
    induction t with
    | zero => simp [affSteps]
    | succ t ih =>
      intro g hg
      simp only [affSteps, List.mem_append, List.mem_cons, List.not_mem_nil] at hg
      rcases hg with h | h | h | h
      · exact ih g h
      all_goals (try subst h); try simp [NoMul]
      exact absurd h (by simp)
  induction k with
  | zero =>
    intro g hg
    simp only [affGates, List.mem_map] at hg
    obtain ⟨a, _, rfl⟩ := hg
    trivial
  | succ k ih =>
    intro g hg
    simp only [affGates, affBlock, List.mem_append, List.mem_cons] at hg
    rcases hg with h | h | h
    · exact ih g h
    · subst h; trivial
    · exact hs _ _ _ g h

theorem affSteps_WF (ins : ℕ) (q : ℕ → ℚ) (N t : ℕ) : WFFrom ins (N + 1) (affSteps q N t) := by
  induction t with
  | zero => exact WFFrom_nil _ _
  | succ t ih =>
    apply WFFrom_append _ _ _ _ ih
    rw [affSteps_length]
    apply WFFrom_cons _ _ _ _ (by simp [Gate.WF]; omega)
    apply WFFrom_singleton
    simp [Gate.WF]

theorem affGates_WF (ins : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) (k : ℕ) :
    WFFrom ins 0 (affGates ins M c k) := by
  induction k with
  | zero =>
    intro j hj
    simp only [affGates, List.length_map, List.length_range] at hj
    simp [affGates, Gate.WF, hj]
  | succ k ih =>
    apply WFFrom_append _ _ _ _ ih
    rw [affGates_length, zero_add]
    exact WFFrom_cons _ _ _ _ trivial (affSteps_WF ins (M k) (affBase ins k) ins)

theorem runF_mulDepth_zero (gs : List Gate) (hg : ∀ g ∈ gs, NoMul g) (j : ℕ) :
    (runF (fun p g => g.mulDepth p) [] gs).getD j 0 = 0 :=
  Nat.le_zero.mp (runF_mulDepth_le 0 [] gs hg (fun j => by simp) j)

theorem affCirc_valid (ins m : ℕ) (M : ℕ → ℕ → ℚ) (c : ℕ → ℚ) :
    (affCirc ins m M c).Valid ins m := by
  refine ⟨wf_of_WFFrom _ _ (affGates_WF ins M c m), by simp [affCirc], ?_⟩
  intro o ho
  simp only [affCirc, List.mem_map, List.mem_range] at ho
  obtain ⟨k, hk, rfl⟩ := ho
  refine ⟨?_, ?_⟩
  · show affOut ins k < (affGates ins M c m).length
    rw [affGates_length]; exact affOut_lt_affBase ins m k hk
  · rw [mulDepths_eq]
    show 2 ^ (runF (fun p g => g.mulDepth p) [] (affGates ins M c m)).getD _ 0 ≤ _
    rw [runF_mulDepth_zero _ (affGates_noMul ins M c m)]
    exact encCircuit_length_pos _

/-! ### Bilinear (dot-product) circuits -/

/-- Stacking two row-indexed families: rows `< m` from the first, rows `m + i` from the second. -/
def stack {β : Type} (m : ℕ) (A B : ℕ → β) : ℕ → β := fun k => if k < m then A k else B (k - m)

/-- The multiplication gates `mul (affOut ins i) (affOut ins (m + i))` for `i < t`. -/
def dotMuls (ins m : ℕ) : ℕ → List Gate
  | 0 => []
  | t + 1 => dotMuls ins m t ++ [Gate.mul (affOut ins t) (affOut ins (m + t))]

/-- The summation gates: `const 0` at position `P + m`, then `add (P + m + i) (P + i)`. -/
def dotSums (P m : ℕ) : ℕ → List Gate
  | 0 => [Gate.const 0]
  | t + 1 => dotSums P m t ++ [Gate.add (P + m + t) (P + t)]

/-- **The bilinear circuit** with `ins` inputs and one output computing
`∑_{i<m} (c₁ i + ∑_l M₁ i l x_l) (c₂ i + ∑_l M₂ i l x_l)`. -/
def dotCirc (ins m : ℕ) (M1 : ℕ → ℕ → ℚ) (c1 : ℕ → ℚ) (M2 : ℕ → ℕ → ℚ) (c2 : ℕ → ℚ) :
    ACircuit where
  gates := affGates ins (stack m M1 M2) (stack m c1 c2) (m + m) ++ dotMuls ins m m ++
    dotSums (affBase ins (m + m)) m m
  outputs := [affBase ins (m + m) + m + m]

theorem dotMuls_length (ins m t : ℕ) : (dotMuls ins m t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [dotMuls, ih]

theorem dotSums_length (P m t : ℕ) : (dotSums P m t).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [dotSums, ih]

theorem dotMuls_run (x : ℕ → ℝ) (ins m : ℕ) (V0 : List ℝ) (hV0 : V0.length = affBase ins (m + m)) :
    ∀ t ≤ m, (runF (fun v g => g.eval x v) V0 (dotMuls ins m t)).length = affBase ins (m + m) + t ∧
      ∀ i < t, (runF (fun v g => g.eval x v) V0 (dotMuls ins m t)).getD (affBase ins (m + m) + i) 0 =
        V0.getD (affOut ins i) 0 * V0.getD (affOut ins (m + i)) 0 := by
  intro t
  induction t with
  | zero => intro _; simp [dotMuls, runF_nil, hV0]
  | succ t ih =>
    intro ht
    obtain ⟨hl, hv⟩ := ih (by omega)
    simp only [dotMuls]
    rw [runF_append, runF_singleton]
    set R := runF (fun v g => g.eval x v) V0 (dotMuls ins m t) with hR
    refine ⟨by simp [hl]; omega, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [getD_append_left _ _ _ _ (by omega)]; exact hv i h
    · subst h
      have := getD_append_single R (Gate.eval x R (Gate.mul (affOut ins i) (affOut ins (m + i)))) 0
      rw [hl] at this
      rw [this]
      simp only [Gate.eval]
      rw [hR, runF_getD_lt _ _ _ _ _ (by rw [hV0]; exact affOut_lt_affBase _ _ _ (by omega)),
        runF_getD_lt _ _ _ _ _ (by rw [hV0]; exact affOut_lt_affBase _ _ _ (by omega))]

theorem dotSums_run (x : ℕ → ℝ) (P m : ℕ) (V1 : List ℝ) (hV1 : V1.length = P + m) :
    ∀ t ≤ m, (runF (fun v g => g.eval x v) V1 (dotSums P m t)).length = P + m + 1 + t ∧
      (runF (fun v g => g.eval x v) V1 (dotSums P m t)).getD (P + m + t) 0 =
        ∑ i ∈ Finset.range t, V1.getD (P + i) 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [dotSums, runF_singleton, List.length_append, hV1, List.length_singleton]
    refine ⟨by simp, ?_⟩
    have := getD_append_single V1 (Gate.eval x V1 (Gate.const 0)) 0
    rw [hV1] at this
    simpa [Gate.eval] using this
  | succ t ih =>
    intro ht
    obtain ⟨hl, hv⟩ := ih (by omega)
    simp only [dotSums]
    rw [runF_append, runF_singleton]
    set R := runF (fun v g => g.eval x v) V1 (dotSums P m t) with hR
    refine ⟨by simp [hl]; omega, ?_⟩
    have := getD_append_single R (Gate.eval x R (Gate.add (P + m + t) (P + t))) 0
    rw [hl, show P + m + 1 + t = P + m + (t + 1) by ring] at this
    rw [this]
    simp only [Gate.eval]
    rw [hv, Finset.sum_range_succ, hR, runF_getD_lt _ _ _ _ _ (by omega)]

theorem stack_lt {β : Type} (m : ℕ) (A B : ℕ → β) (i : ℕ) (h : i < m) : stack m A B i = A i := by
  simp [stack, h]

theorem stack_add {β : Type} (m : ℕ) (A B : ℕ → β) (i : ℕ) : stack m A B (m + i) = B i := by
  simp [stack]

theorem dotCirc_eval (ins m : ℕ) (M1 : ℕ → ℕ → ℚ) (c1 : ℕ → ℚ) (M2 : ℕ → ℕ → ℚ) (c2 : ℕ → ℚ)
    (x : ℕ → ℝ) :
    (dotCirc ins m M1 c1 M2 c2).eval x 0 =
      ∑ i ∈ Finset.range m, ((c1 i : ℝ) + ∑ l ∈ Finset.range ins, (M1 i l : ℝ) * x l) *
        ((c2 i : ℝ) + ∑ l ∈ Finset.range ins, (M2 i l : ℝ) * x l) := by
  obtain ⟨hl0, -, hv0⟩ := affGates_run x ins (stack m M1 M2) (stack m c1 c2) (m + m)
  set V0 := runF (fun v g => g.eval x v) [] (affGates ins (stack m M1 M2) (stack m c1 c2) (m + m))
    with hV0
  obtain ⟨hl1, hv1⟩ := dotMuls_run x ins m V0 hl0 m le_rfl
  set V1 := runF (fun v g => g.eval x v) V0 (dotMuls ins m m) with hV1
  obtain ⟨-, hv2⟩ := dotSums_run x (affBase ins (m + m)) m V1 hl1 m le_rfl
  rw [ACircuit.eval, values_eq]
  simp only [dotCirc, runF_append, List.getD_cons_zero]
  rw [← hV0, ← hV1, hv2]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hv1 i hi, hv0 i (by omega), hv0 (m + i) (by omega), stack_lt _ _ _ _ hi,
    stack_add, stack_add]
  congr 2
  · apply Finset.sum_congr rfl; intro l _; rw [stack_lt _ _ _ _ hi]

theorem dotMuls_WF (ins m : ℕ) : ∀ t ≤ m, WFFrom ins (affBase ins (m + m)) (dotMuls ins m t) := by
  intro t
  induction t with
  | zero => intro _; exact WFFrom_nil _ _
  | succ t ih =>
    intro ht
    apply WFFrom_append _ _ _ _ (ih (by omega))
    apply WFFrom_singleton
    simp only [Gate.WF, dotMuls_length]
    exact ⟨by have := affOut_lt_affBase ins (m + m) t (by omega); omega,
      by have := affOut_lt_affBase ins (m + m) (m + t) (by omega); omega⟩

theorem dotSums_WF (ins P m t : ℕ) : WFFrom ins (P + m) (dotSums P m t) := by
  induction t with
  | zero => exact WFFrom_singleton _ _ _ trivial
  | succ t ih =>
    apply WFFrom_append _ _ _ _ ih
    apply WFFrom_singleton
    simp only [Gate.WF, dotSums_length]
    omega

theorem dotSums_noMul (P m t : ℕ) : ∀ g ∈ dotSums P m t, NoMul g := by
  induction t with
  | zero => intro g hg; simp [dotSums] at hg; subst hg; trivial
  | succ t ih =>
    intro g hg
    simp only [dotSums, List.mem_append, List.mem_singleton] at hg
    rcases hg with h | h
    · exact ih g h
    · subst h; trivial

theorem dotMuls_depth (ins m : ℕ) (D0 : List ℕ) (hD0 : D0.length = affBase ins (m + m))
    (hz : ∀ j, D0.getD j 0 = 0) :
    ∀ t ≤ m, (runF (fun p g => g.mulDepth p) D0 (dotMuls ins m t)).length = affBase ins (m + m) + t ∧
      ∀ j, (runF (fun p g => g.mulDepth p) D0 (dotMuls ins m t)).getD j 0 ≤ 1 := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨by simp [dotMuls, runF_nil, hD0], fun j => ?_⟩
    simp only [dotMuls, runF_nil, hz j]; exact Nat.zero_le _
  | succ t ih =>
    intro ht
    obtain ⟨hl, hv⟩ := ih (by omega)
    simp only [dotMuls]
    rw [runF_append, runF_singleton]
    set R := runF (fun p g => g.mulDepth p) D0 (dotMuls ins m t) with hR
    refine ⟨by simp [hl]; omega, ?_⟩
    apply getD_snoc_le _ _ _ hv
    simp only [Gate.mulDepth]
    rw [hR, runF_getD_lt _ _ _ _ _ (by rw [hD0]; exact affOut_lt_affBase _ _ _ (by omega)),
      runF_getD_lt _ _ _ _ _ (by rw [hD0]; exact affOut_lt_affBase _ _ _ (by omega)), hz, hz]
    simp

theorem dotCirc_valid (ins m : ℕ) (M1 : ℕ → ℕ → ℚ) (c1 : ℕ → ℚ) (M2 : ℕ → ℕ → ℚ) (c2 : ℕ → ℚ) :
    (dotCirc ins m M1 c1 M2 c2).Valid ins 1 := by
  have hlen : (dotCirc ins m M1 c1 M2 c2).gates.length = affBase ins (m + m) + m + (m + 1) := by
    simp [dotCirc, affGates_length, dotMuls_length, dotSums_length]; omega
  refine ⟨wf_of_WFFrom _ _ ?_, rfl, ?_⟩
  · apply WFFrom_append
    · apply WFFrom_append _ _ _ _ (affGates_WF _ _ _ _)
      rw [affGates_length, zero_add]
      exact dotMuls_WF ins m m le_rfl
    · simp only [List.length_append, affGates_length, dotMuls_length, zero_add]
      exact dotSums_WF _ _ _ _
  · intro o ho
    simp only [dotCirc, List.mem_singleton] at ho
    subst ho
    refine ⟨by rw [hlen]; omega, ?_⟩
    rw [mulDepths_eq]
    simp only [dotCirc, runF_append]
    set D0 := runF (fun p g => g.mulDepth p) [] (affGates ins (stack m M1 M2) (stack m c1 c2) (m + m))
      with hD0
    have hD0l : D0.length = affBase ins (m + m) := by
      rw [hD0, runF_length]; simp [affGates_length]
    have hz : ∀ j, D0.getD j 0 = 0 := fun j => runF_mulDepth_zero _ (affGates_noMul _ _ _ _) j
    obtain ⟨-, hb⟩ := dotMuls_depth ins m D0 hD0l hz m le_rfl
    have h1 := runF_mulDepth_le 1 _ _ (dotSums_noMul (affBase ins (m + m)) m m) hb
      (affBase ins (m + m) + m + m)
    have h2 := two_le_encCircuit_length (dotCirc ins m M1 c1 M2 c2)
    calc 2 ^ _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
      _ ≤ _ := h2

/-! ### Inputs `joinInput`, `vecInput` and matrices -/

theorem sum_range_joinInput (d : ℕ) (a : ℕ → ℝ) (x y : Fin d → ℝ) :
    ∑ l ∈ Finset.range (d + d), a l * joinInput d x y l =
      ∑ i : Fin d, a i * x i + ∑ i : Fin d, a (d + i) * y i := by
  rw [Finset.sum_range_add, Finset.sum_range, Finset.sum_range]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; simp [joinInput, i.isLt]
  · apply Finset.sum_congr rfl; intro i _
    have h1 : ¬ (d + (i : ℕ) < d) := by omega
    have h2 : d + (i : ℕ) < d + d := by omega
    simp only [joinInput, dif_neg h1, dif_pos h2]
    congr 2
    ext; simp

theorem sum_range_vecInput (n : ℕ) (a : ℕ → ℝ) (z : Fin n → ℝ) :
    ∑ l ∈ Finset.range n, a l * vecInput n z l = ∑ i : Fin n, a i * z i := by
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl; intro i _; simp [vecInput, i.isLt]

/-- A rational `d × d` matrix extended by zero to `ℕ × ℕ`. -/
def extM {d : ℕ} (D : Fin d → Fin d → ℚ) : ℕ → ℕ → ℚ := fun i j =>
  if h : i < d ∧ j < d then D ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- A rational vector extended by zero to `ℕ`. -/
def extV {d : ℕ} (c : Fin d → ℚ) : ℕ → ℚ := fun i => if h : i < d then c ⟨i, h⟩ else 0

theorem extM_apply {d : ℕ} (D : Fin d → Fin d → ℚ) (i j : Fin d) : extM D i j = D i j := by
  simp [extM]

theorem extV_apply {d : ℕ} (c : Fin d → ℚ) (i : Fin d) : extV c i = c i := by
  simp [extV]

/-- The `2 × 2` block matrix `[[A₁₁, A₁₂], [A₂₁, A₂₂]]` with `d × d` blocks (rows and columns
`< d` in the first block). -/
def blk (d : ℕ) (A11 A12 A21 A22 : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ := fun k l =>
  if k < d then (if l < d then A11 k l else A12 k (l - d))
  else (if l < d then A21 (k - d) l else A22 (k - d) (l - d))

/-- A vector `(c₁, c₂)` with `d`-blocks. -/
def blkV (d : ℕ) (c1 c2 : ℕ → ℚ) : ℕ → ℚ := fun k => if k < d then c1 k else c2 (k - d)

/-- `(D *ᵥ y)ᵢ` as a sum with the zero-extended matrix. -/
theorem sum_extM_mulVec {d : ℕ} (D : Fin d → Fin d → ℚ) (y : Fin d → ℝ) (i : Fin d) :
    ∑ j : Fin d, (extM D i j : ℝ) * y j =
      ((Matrix.of fun a b => (D a b : ℝ)) *ᵥ y) i := by
  simp [Matrix.mulVec, dotProduct, extM_apply]

/-- `(Dᵀ *ᵥ x)ᵢ` as a sum with the zero-extended matrix. -/
theorem sum_extM_mulVec_transpose {d : ℕ} (D : Fin d → Fin d → ℚ) (x : Fin d → ℝ) (i : Fin d) :
    ∑ j : Fin d, (extM D j i : ℝ) * x j =
      ((Matrix.of fun a b => (D a b : ℝ))ᵀ *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct, extM_apply]

/-- Affine circuit on `joinInput`: first-block outputs. -/
theorem affCirc_eval_join_fst (d : ℕ) (A11 A12 A21 A22 : ℕ → ℕ → ℚ) (c1 c2 : ℕ → ℚ)
    (x y : Fin d → ℝ) (i : Fin d) :
    (affCirc (d + d) (d + d) (blk d A11 A12 A21 A22) (blkV d c1 c2)).eval (joinInput d x y) i =
      (c1 i : ℝ) + ∑ j : Fin d, (A11 i j : ℝ) * x j + ∑ j : Fin d, (A12 i j : ℝ) * y j := by
  rw [affCirc_eval _ _ _ _ _ _ (by omega)]
  rw [sum_range_joinInput d (fun l => ((blk d A11 A12 A21 A22 i l : ℚ) : ℝ)) x y]
  simp [blk, blkV, i.isLt, add_assoc]

/-- Affine circuit on `joinInput`: second-block outputs. -/
theorem affCirc_eval_join_snd (d : ℕ) (A11 A12 A21 A22 : ℕ → ℕ → ℚ) (c1 c2 : ℕ → ℚ)
    (x y : Fin d → ℝ) (i : Fin d) :
    (affCirc (d + d) (d + d) (blk d A11 A12 A21 A22) (blkV d c1 c2)).eval (joinInput d x y)
        (d + i) =
      (c2 i : ℝ) + ∑ j : Fin d, (A21 i j : ℝ) * x j + ∑ j : Fin d, (A22 i j : ℝ) * y j := by
  rw [affCirc_eval _ _ _ _ _ _ (by omega)]
  rw [sum_range_joinInput d (fun l => ((blk d A11 A12 A21 A22 (d + i) l : ℚ) : ℝ)) x y]
  simp [blk, blkV, add_assoc]

/-- Bilinear circuit on `joinInput` with row data given by `d × 2d` blocks:
`∑ᵢ (a₁ + A₁ x + B₁ y)ᵢ (a₂ + A₂ x + B₂ y)ᵢ`. -/
theorem dotCirc_eval_join (d : ℕ) (A1 B1 : ℕ → ℕ → ℚ) (a1 : ℕ → ℚ) (A2 B2 : ℕ → ℕ → ℚ)
    (a2 : ℕ → ℚ) (x y : Fin d → ℝ) :
    (dotCirc (d + d) d (fun i l => if l < d then A1 i l else B1 i (l - d)) a1
        (fun i l => if l < d then A2 i l else B2 i (l - d)) a2).eval (joinInput d x y) 0 =
      ∑ i : Fin d, ((a1 i : ℝ) + ∑ j : Fin d, (A1 i j : ℝ) * x j + ∑ j : Fin d, (B1 i j : ℝ) * y j) *
        ((a2 i : ℝ) + ∑ j : Fin d, (A2 i j : ℝ) * x j + ∑ j : Fin d, (B2 i j : ℝ) * y j) := by
  rw [dotCirc_eval, Finset.sum_range]
  apply Finset.sum_congr rfl; intro i _
  rw [sum_range_joinInput d (fun l => (((if l < d then A1 i l else B1 i (l - d)) : ℚ) : ℝ)) x y,
    sum_range_joinInput d (fun l => (((if l < d then A2 i l else B2 i (l - d)) : ℚ) : ℝ)) x y]
  simp [add_assoc]

end CoupledMinMaxHardness.Circ


