-- Prove2me | Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
-- name    : EFXMultigraph_OracleLib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:30:06.240506+00:00
-- url     : https://prove2.me/theorems/ff33a54b-c498-5d16-8615-a6e45c7d8826
-- title:
--   Value-oracle program combinators (bind, ask, budgets, loops, try-and-verify)
-- statement:
--   Combinators for the value-oracle cost model of the mission (Section 4 of the mission description: an algorithm is a finite tree of value queries $v_i(S)$, its cost is the number of queries on the path followed).
--
--   1. **Monad structure.** `OracleProg.bind` composes programs; the output of a composition is computed by feeding the output of the first program to the second, and its number of queries is the sum of the two query counts.
--   2. **Asking a list of pairs.** `ask L` queries $v_i(S)$ for every pair $(i,S)$ of a list $L$ and returns the table $w$ that agrees with $v$ on $L$ and is $0$ elsewhere; it makes exactly $|L|$ queries.
--   3. **Budgets and loops.** `limit k p` runs $p$ with a budget of $k$ queries; `loop` iterates a step program at most a given number of times, with a specification lemma (invariant, termination certificate, chain-length bound).
--   4. **Verification.** `verifyEFX Y` decides whether $Y$ is a complete EFX allocation with $n + n^2 m$ queries.
--   5. **Combinators for** `PolyTimeFrom` **and** `PolyTimeEFXFrom`: monotonicity, sequential composition, discrete steps, one round of queries, and the *try-and-verify* rule: two polynomial-time complete-EFX constructions for preconditions $P$ and $P'$ give one for $P \lor P'$ (run the first within its budget and verify the output, otherwise run the second). The same idea searches over all quadruples of agents for an existential precondition.
--
--   These are generic tools used to assemble the polynomial-time claims of the paper (Theorem 3.4 and the lemmas stated "in polynomial time") from their parts.
--
--   **Formalization Note** The combinators only manipulate `OracleProg` trees and the polynomial bound; they contain no mathematics of the paper.
-- source:
--   Mission description, Section 4 (computational contract); arXiv:2606.18665v1, Theorem 3.4 (p. 11)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

namespace OracleProg

variable {n m : ℕ} {α β γ : Type}

/-- Sequential composition of value-oracle programs. -/
def bind : OracleProg n m α → (α → OracleProg n m β) → OracleProg n m β
  | ret a, f => f a
  | query i S k, f => query i S (fun r => bind (k r) f)

instance : Monad (OracleProg n m) where
  pure := ret
  bind := bind

@[simp] lemma pure_eq (a : α) : (pure a : OracleProg n m α) = ret a := rfl

@[simp] lemma bind_eq (p : OracleProg n m α) (f : α → OracleProg n m β) :
    p >>= f = bind p f := rfl

@[simp] lemma eval_ret (v : Fin n → Finset (Fin m) → ℝ) (a : α) :
    (ret a : OracleProg n m α).eval v = a := rfl

@[simp] lemma eval_query (v : Fin n → Finset (Fin m) → ℝ) (i : Fin n) (S : Finset (Fin m))
    (k : ℝ → OracleProg n m α) : (query i S k).eval v = (k (v i S)).eval v := rfl

@[simp] lemma queries_ret (v : Fin n → Finset (Fin m) → ℝ) (a : α) :
    (ret a : OracleProg n m α).queries v = 0 := rfl

@[simp] lemma queries_query (v : Fin n → Finset (Fin m) → ℝ) (i : Fin n) (S : Finset (Fin m))
    (k : ℝ → OracleProg n m α) : (query i S k).queries v = (k (v i S)).queries v + 1 := rfl

@[simp] lemma eval_bind (v : Fin n → Finset (Fin m) → ℝ) (p : OracleProg n m α)
    (f : α → OracleProg n m β) : (bind p f).eval v = (f (p.eval v)).eval v := by
  induction p with
  | ret a => rfl
  | query i S k ih => exact ih (v i S)

@[simp] lemma queries_bind (v : Fin n → Finset (Fin m) → ℝ) (p : OracleProg n m α)
    (f : α → OracleProg n m β) :
    (bind p f).queries v = p.queries v + (f (p.eval v)).queries v := by
  induction p with
  | ret a => simp [bind]
  | query i S k ih =>
    show (bind (k (v i S)) f).queries v + 1 = _
    rw [ih (v i S)]; simp; omega

/-- `restrictTo L v`: the valuation that agrees with `v` on the queried pairs `L` and is `0`
elsewhere (what a program knows after asking every pair of `L`). -/
noncomputable def restrictTo (L : List (Fin n × Finset (Fin m))) (v : Fin n → Finset (Fin m) → ℝ) :
    Fin n → Finset (Fin m) → ℝ :=
  fun i S => if (i, S) ∈ L then v i S else 0

lemma restrictTo_of_mem {L : List (Fin n × Finset (Fin m))} {v : Fin n → Finset (Fin m) → ℝ}
    {i : Fin n} {S : Finset (Fin m)} (h : (i, S) ∈ L) : restrictTo L v i S = v i S := by
  simp [restrictTo, h]

/-- Ask the oracle for every pair of `L`; return the table of answers (as `restrictTo L v`). -/
noncomputable def ask : List (Fin n × Finset (Fin m)) → OracleProg n m (Fin n → Finset (Fin m) → ℝ)
  | [] => ret (fun _ _ => 0)
  | q :: L => query q.1 q.2 (fun r => bind (ask L)
      (fun w => ret (fun i S => if (i, S) = q then r else w i S)))

@[simp] lemma eval_ask (v : Fin n → Finset (Fin m) → ℝ) (L : List (Fin n × Finset (Fin m))) :
    (ask L).eval v = restrictTo L v := by
  induction L with
  | nil => funext i S; simp [ask, restrictTo]
  | cons q L ih =>
    funext i S
    simp only [ask, eval_query, eval_bind, ih, eval_ret, restrictTo, List.mem_cons]
    by_cases h : (i, S) = q
    · subst h; simp
    · simp [h]

@[simp] lemma queries_ask (v : Fin n → Finset (Fin m) → ℝ) (L : List (Fin n × Finset (Fin m))) :
    (ask L).queries v = L.length := by
  induction L with
  | nil => rfl
  | cons q L ih => simp [ask, ih]

/-- Run `p` with a budget of `k` queries: `some` of its output if it finishes within the budget,
`none` otherwise. -/
def limit : ℕ → OracleProg n m α → OracleProg n m (Option α)
  | _, ret a => ret (some a)
  | 0, query _ _ _ => ret none
  | k + 1, query i S c => query i S (fun r => limit k (c r))

lemma eval_limit_of_le (v : Fin n → Finset (Fin m) → ℝ) :
    ∀ (k : ℕ) (p : OracleProg n m α), p.queries v ≤ k → (limit k p).eval v = some (p.eval v)
  | k, ret a, _ => by cases k <;> rfl
  | 0, query i S c, h => by simp at h
  | k + 1, query i S c, h => by
    simp only [limit, eval_query]
    exact eval_limit_of_le v k (c (v i S)) (by simp at h; omega)

lemma eval_limit_some (v : Fin n → Finset (Fin m) → ℝ) :
    ∀ (k : ℕ) (p : OracleProg n m α) (a : α), (limit k p).eval v = some a → p.eval v = a
  | _, ret b, a, h => by simpa [limit] using h
  | 0, query i S c, a, h => by simp [limit] at h
  | k + 1, query i S c, a, h => by
    simp only [limit, eval_query] at h ⊢
    exact eval_limit_some v k (c (v i S)) a h

lemma queries_limit_le (v : Fin n → Finset (Fin m) → ℝ) :
    ∀ (k : ℕ) (p : OracleProg n m α), (limit k p).queries v ≤ k
  | _, ret a => by simp [limit]
  | 0, query i S c => by simp [limit]
  | k + 1, query i S c => by
    simp only [limit, queries_query]
    have := queries_limit_le v k (c (v i S)); omega

/-- Iterate `step` at most `fuel` times, stopping as soon as it returns `none`. -/
def loop (step : β → OracleProg n m (Option β)) : ℕ → β → OracleProg n m β
  | 0, s => ret s
  | k + 1, s => bind (step s) (fun o => match o with
      | none => ret s
      | some s' => loop step k s')

/-- Specification of `loop`: if `Inv` is preserved by successful steps (which are `R`-steps), a
step returning `none` certifies `Done`, every step costs at most `c` queries, and every `R`-chain
starting at an `Inv`-state has length at most `N`, then `loop step (N+1) s` ends in a state with
`Inv ∧ Done`, reachable by `R`-steps, using at most `(N+1) * c` queries. -/
lemma loop_spec (v : Fin n → Finset (Fin m) → ℝ) (step : β → OracleProg n m (Option β))
    (Inv Done : β → Prop) (R : β → β → Prop) (c : ℕ)
    (hstep : ∀ s, Inv s → ∀ s', (step s).eval v = some s' → R s s' ∧ Inv s')
    (hdone : ∀ s, Inv s → (step s).eval v = none → Done s)
    (hcost : ∀ s, Inv s → (step s).queries v ≤ c) :
    ∀ (k : ℕ) (s : β), Inv s →
      (∀ (f : ℕ → β) (len : ℕ), f 0 = s → (∀ i < len, R (f i) (f (i + 1))) → len < k) →
      Inv ((loop step k s).eval v) ∧ Done ((loop step k s).eval v) ∧
        Relation.ReflTransGen R s ((loop step k s).eval v) ∧
        (loop step k s).queries v ≤ k * c := by
  intro k
  induction k with
  | zero =>
    intro s _ hb
    exact absurd (hb (fun _ => s) 0 rfl (by intro i hi; omega)) (by omega)
  | succ k ih =>
    intro s hs hb
    simp only [loop, eval_bind, queries_bind]
    cases hst : (step s).eval v with
    | none =>
      simp only [eval_ret, queries_ret]
      refine ⟨hs, hdone s hs hst, Relation.ReflTransGen.refl, ?_⟩
      have := hcost s hs; nlinarith
    | some s' =>
      obtain ⟨hR, hs'⟩ := hstep s hs s' hst
      have hb' : ∀ (f : ℕ → β) (len : ℕ), f 0 = s' → (∀ i < len, R (f i) (f (i + 1))) →
          len < k := by
        intro f len hf0 hf
        have := hb (fun i => if i = 0 then s else f (i - 1)) (len + 1) (by simp) (by
          intro i hi
          rcases i with _ | i
          · simpa [hf0] using hR
          · simpa using hf i (by omega))
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih s' hs' hb'
      refine ⟨h1, h2, Relation.ReflTransGen.head hR h3, ?_⟩
      have := hcost s hs
      simp only at h4 ⊢
      nlinarith

end OracleProg

/-! ## Polynomial bounds -/

lemma natPoly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- `(X + 1)^k` bounds every monomial `x^j` with `j ≤ k`. -/
lemma pow_le_succ_pow (x j k : ℕ) (h : j ≤ k) : x ^ j ≤ (x + 1) ^ k :=
  le_trans (Nat.pow_le_pow_left (Nat.le_succ x) j) (Nat.pow_le_pow_right (Nat.succ_pos x) h)

/-! ## Verifying a complete EFX allocation with polynomially many queries -/

/-- The pairs queried to check that `Y` is EFX: `(i, Y_i)` and `(i, Y_j \ g)`. -/
def efxQueries {n m : ℕ} (Y : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun i => (i, Y i)) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
      (List.finRange m).map (fun g => (i, (Y j).erase g))))

lemma efxQueries_length {n m : ℕ} (Y : Alloc n m) : (efxQueries Y).length = n + n * (n * m) := by
  simp [efxQueries, List.length_flatMap, List.sum_replicate]

lemma isEFX_restrict {n m : ℕ} (Y : Alloc n m) (v : Fin n → Finset (Fin m) → ℝ) :
    IsEFX (OracleProg.restrictTo (efxQueries Y) v) Y ↔ IsEFX v Y := by
  have h1 : ∀ i, OracleProg.restrictTo (efxQueries Y) v i (Y i) = v i (Y i) := fun i =>
    OracleProg.restrictTo_of_mem (by simp [efxQueries])
  have h2 : ∀ i j g, OracleProg.restrictTo (efxQueries Y) v i ((Y j).erase g) = v i ((Y j).erase g) :=
    fun i j g => OracleProg.restrictTo_of_mem (by
      simp only [efxQueries, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
        true_and]
      right; exact ⟨i, j, g, rfl⟩)
  simp only [IsEFX, StronglyEnvies, StronglyEnviesBundle, h1, h2]

/-- A program deciding whether `Y` is a complete EFX allocation. -/
noncomputable def verifyEFX {n m : ℕ} (Y : Alloc n m) : OracleProg n m Bool :=
  OracleProg.bind (OracleProg.ask (efxQueries Y))
    (fun w => OracleProg.ret (decide (IsCompleteEFX w Y)))

lemma eval_verifyEFX {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (Y : Alloc n m) :
    (verifyEFX Y).eval v = decide (IsCompleteEFX v Y) := by
  simp only [verifyEFX, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret,
    IsCompleteEFX, isEFX_restrict]
  exact decide_eq_decide.mpr Iff.rfl

lemma queries_verifyEFX {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (Y : Alloc n m) :
    (verifyEFX Y).queries v = n + n * (n * m) := by
  simp [verifyEFX, efxQueries_length]

/-! ## Combinators for `PolyTimeFrom` / `PolyTimeEFXFrom` -/

section Combinators

variable {P P' : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Prop}
variable {Q Q' : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Alloc n m → Prop}

/-- Weaken the precondition and strengthen nothing: monotonicity of `PolyTimeFrom`. -/
lemma PolyTimeFrom.mono (h : PolyTimeFrom P Q)
    (hP : ∀ n m I U X, I.Cancelable → P' n m I U X → P n m I U X)
    (hQ : ∀ n m I U X Y, I.Cancelable → P' n m I U X → Q n m I U X Y → Q' n m I U X Y) :
    PolyTimeFrom P' Q' := by
  obtain ⟨A, p, hA⟩ := h
  refine ⟨A, p, fun n m I U X hI hP' => ?_⟩
  obtain ⟨h1, h2⟩ := hA n m I U X hI (hP n m I U X hI hP')
  exact ⟨hQ n m I U X _ hI hP' h1, h2⟩

lemma PolyTimeEFXFrom.mono (h : PolyTimeEFXFrom P)
    (hP : ∀ n m I U X, I.Cancelable → P' n m I U X → P n m I U X) : PolyTimeEFXFrom P' :=
  PolyTimeFrom.mono h hP (fun _ _ _ _ _ _ _ _ h => h)

/-- A polynomial-time construction gives existence. -/
lemma PolyTimeFrom.exists (h : PolyTimeFrom P Q) {n m : ℕ} (I : MultigraphInstance n m)
    (hI : I.Cancelable) (U : UnitBundles I) (X : Alloc n m) (hP : P n m I U X) :
    ∃ Y, Q n m I U X Y := by
  obtain ⟨A, p, hA⟩ := h
  exact ⟨_, (hA n m I U X hI hP).1⟩

lemma PolyTimeEFXFrom.exists (h : PolyTimeEFXFrom P) {n m : ℕ} (I : MultigraphInstance n m)
    (hI : I.Cancelable) (U : UnitBundles I) (X : Alloc n m) (hP : P n m I U X) :
    ∃ Y, IsCompleteEFX I.v Y :=
  PolyTimeFrom.exists h I hI U X hP

/-- Sequential composition: a polynomial-time stage producing `Y` with `Q X Y`, followed by a
polynomial-time construction from any `Y` satisfying `P₂`. -/
lemma PolyTimeFrom.comp
    {P₂ : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Prop}
    {Q₂ : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Alloc n m → Prop}
    (h1 : PolyTimeFrom P Q) (h2 : PolyTimeFrom P₂ Q₂)
    (h12 : ∀ n m I U X Y, I.Cancelable → P n m I U X → Q n m I U X Y → P₂ n m I U Y) :
    PolyTimeFrom P (fun n m I U X Z => ∃ Y, Q n m I U X Y ∧ Q₂ n m I U Y Z) := by
  obtain ⟨A1, p1, hA1⟩ := h1
  obtain ⟨A2, p2, hA2⟩ := h2
  refine ⟨fun n m Γ a b X => OracleProg.bind (A1 n m Γ a b X) (fun Y => A2 n m Γ a b Y),
    p1 + p2, fun n m I U X hI hP => ?_⟩
  obtain ⟨hq1, hc1⟩ := hA1 n m I U X hI hP
  obtain ⟨hq2, hc2⟩ := hA2 n m I U _ hI (h12 n m I U X _ hI hP hq1)
  refine ⟨⟨_, hq1, by simpa using hq2⟩, ?_⟩
  simp only [OracleProg.queries_bind, Polynomial.eval_add]
  omega

/-- Composition into a final complete-EFX construction. -/
lemma PolyTimeEFXFrom.comp
    {P₂ : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Prop}
    (h1 : PolyTimeFrom P Q) (h2 : PolyTimeEFXFrom P₂)
    (h12 : ∀ n m I U X Y, I.Cancelable → P n m I U X → Q n m I U X Y → P₂ n m I U Y) :
    PolyTimeEFXFrom P :=
  PolyTimeFrom.mono (PolyTimeFrom.comp h1 h2 h12) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ ⟨_, _, h⟩ => h)

/-- A purely discrete step (no queries): `Y = f Γ a b X`. -/
lemma PolyTimeFrom.ofFun
    (f : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Alloc n m)
    (hf : ∀ n m I U X, I.Cancelable → P n m I U X → Q n m I U X (f n m I.graph U.a U.b X)) :
    PolyTimeFrom P Q :=
  ⟨fun n m Γ a b X => OracleProg.ret (f n m Γ a b X), 0, fun n m I U X hI hP =>
    ⟨hf n m I U X hI hP, by simp⟩⟩

/-- One round of queries: ask the pairs `L Γ a b X` (polynomially many), then output
`f Γ a b X w` where `w = restrictTo L v` is the table of answers. -/
lemma PolyTimeFrom.ofAsk
    (L : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → List (Fin n × Finset (Fin m)))
    (f : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → (Fin n → Finset (Fin m) → ℝ) → Alloc n m)
    (pL : Polynomial ℕ) (hL : ∀ n m (Γ : Multigraph n m) a b X, (L n m Γ a b X).length ≤ pL.eval (n + m))
    (hf : ∀ n m I U X, I.Cancelable → P n m I U X →
      Q n m I U X (f n m I.graph U.a U.b X (OracleProg.restrictTo (L n m I.graph U.a U.b X) I.v))) :
    PolyTimeFrom P Q :=
  ⟨fun n m Γ a b X => OracleProg.bind (OracleProg.ask (L n m Γ a b X))
      (fun w => OracleProg.ret (f n m Γ a b X w)), pL, fun n m I U X hI hP =>
    ⟨by simpa using hf n m I U X hI hP, by simpa using hL n m I.graph U.a U.b X⟩⟩

/-- **Try and verify.** Two polynomial-time complete-EFX constructions combine into one for the
disjunction of their preconditions: run the first within its budget and verify its output; if
that fails, run the second. No case distinction on the preconditions is needed. -/
lemma PolyTimeEFXFrom.or (h1 : PolyTimeEFXFrom P) (h2 : PolyTimeEFXFrom P') :
    PolyTimeEFXFrom (fun n m I U X => P n m I U X ∨ P' n m I U X) := by
  obtain ⟨A1, p1, hA1⟩ := h1
  obtain ⟨A2, p2, hA2⟩ := h2
  let second : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → OracleProg n m (Alloc n m) :=
    fun n m Γ a b X => OracleProg.bind (OracleProg.limit (p2.eval (n + m)) (A2 n m Γ a b X))
      (fun r => OracleProg.ret (r.getD (fun _ => ∅)))
  refine ⟨fun n m Γ a b X =>
      OracleProg.bind (OracleProg.limit (p1.eval (n + m)) (A1 n m Γ a b X)) (fun r =>
        match r with
        | none => second n m Γ a b X
        | some Y => OracleProg.bind (verifyEFX Y) (fun ok =>
            if ok then OracleProg.ret Y else second n m Γ a b X)),
    p1 + (Polynomial.X + Polynomial.X ^ 3) + p2, fun n m I U X hI hP => ?_⟩
  have hsec_q : (second n m I.graph U.a U.b X).queries I.v ≤ p2.eval (n + m) := by
    simp only [second, OracleProg.queries_bind, OracleProg.queries_ret, add_zero]
    exact OracleProg.queries_limit_le _ _ _
  have hver : (n + n * (n * m)) ≤ (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℕ).eval (n + m) := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
    have : n * (n * m) ≤ (n + m) ^ 3 := by
      calc n * (n * m) ≤ (n + m) * ((n + m) * (n + m)) := by
            gcongr <;> omega
        _ = (n + m) ^ 3 := by ring
    omega
  have hl1 := OracleProg.queries_limit_le I.v (p1.eval (n + m)) (A1 n m I.graph U.a U.b X)
  constructor
  · simp only [OracleProg.eval_bind]
    cases hr : (OracleProg.limit (p1.eval (n + m)) (A1 n m I.graph U.a U.b X)).eval I.v with
    | none =>
      -- the first program ran out of budget, so `P` fails and `P'` holds
      have hnP : ¬ P n m I U X := by
        intro hP1
        rw [OracleProg.eval_limit_of_le _ _ _ (hA1 n m I U X hI hP1).2] at hr
        cases hr
      have hP' : P' n m I U X := hP.resolve_left hnP
      simp only [second, OracleProg.eval_bind, OracleProg.eval_ret]
      rw [OracleProg.eval_limit_of_le _ _ _ (hA2 n m I U X hI hP').2]
      exact (hA2 n m I U X hI hP').1
    | some Y =>
      simp only [OracleProg.eval_bind, eval_verifyEFX]
      by_cases hY : IsCompleteEFX I.v Y
      · simp [hY]
      · have hnP : ¬ P n m I U X := by
          intro hP1
          have := OracleProg.eval_limit_some _ _ _ _ hr
          exact hY (this ▸ (hA1 n m I U X hI hP1).1)
        have hP' : P' n m I U X := hP.resolve_left hnP
        simp only [hY, decide_false, Bool.false_eq_true, if_false, second, OracleProg.eval_bind,
          OracleProg.eval_ret]
        rw [OracleProg.eval_limit_of_le _ _ _ (hA2 n m I U X hI hP').2]
        exact (hA2 n m I U X hI hP').1
  · have hver' := hver
    rw [Polynomial.eval_add] at hver'
    simp only [OracleProg.queries_bind, Polynomial.eval_add]
    cases hr : (OracleProg.limit (p1.eval (n + m)) (A1 n m I.graph U.a U.b X)).eval I.v with
    | none =>
      simp only
      omega
    | some Y =>
      simp only [OracleProg.queries_bind, queries_verifyEFX]
      split_ifs <;> (try simp only [OracleProg.queries_ret]) <;> omega

/-- Polynomial-time constructions with a parameter: one uniform algorithm also receiving four
agents `(i, j, k, l)`. -/
def PolyTimeEFXFrom4
    (P : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m →
      Fin n → Fin n → Fin n → Fin n → Prop) : Prop :=
  ∃ (A : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
        (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → Fin n → Fin n → Fin n →
          OracleProg n m (Alloc n m))
    (p : Polynomial ℕ),
    ∀ (n m : ℕ) (I : MultigraphInstance n m) (U : UnitBundles I) (X : Alloc n m)
      (i j k l : Fin n), I.Cancelable → P n m I U X i j k l →
        IsCompleteEFX I.v ((A n m I.graph U.a U.b X i j k l).eval I.v) ∧
          (A n m I.graph U.a U.b X i j k l).queries I.v ≤ p.eval (n + m)

/-- Search over all quadruples of agents (try and verify each): a uniform parametrised
construction gives one for the existential precondition. -/
lemma PolyTimeEFXFrom4.exists
    {P : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m →
      Fin n → Fin n → Fin n → Fin n → Prop}
    (h : PolyTimeEFXFrom4 P) :
    PolyTimeEFXFrom (fun n m I U X => ∃ i j k l, P n m I U X i j k l) := by
  obtain ⟨A, p, hA⟩ := h
  -- all quadruples
  let quads : ∀ n : ℕ, List (Fin n × Fin n × Fin n × Fin n) := fun n =>
    (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
      (List.finRange n).flatMap fun k => (List.finRange n).map fun l => (i, j, k, l)
  have hquads : ∀ n, (quads n).length = n * (n * (n * n)) := by
    intro n; simp [quads, List.length_flatMap, List.sum_replicate]
  have hmem : ∀ n (i j k l : Fin n), (i, j, k, l) ∈ quads n := by
    intro n i j k l; simp [quads]
  -- try the candidates in order; return the first verified output
  let tryAll : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → List (Fin n × Fin n × Fin n × Fin n) →
        OracleProg n m (Alloc n m) :=
    fun n m Γ a b X => fun L => L.foldr (fun q rest =>
      OracleProg.bind (OracleProg.limit (p.eval (n + m)) (A n m Γ a b X q.1 q.2.1 q.2.2.1 q.2.2.2))
        (fun r => match r with
          | none => rest
          | some Y => OracleProg.bind (verifyEFX Y) (fun ok => if ok then OracleProg.ret Y else rest)))
      (OracleProg.ret (fun _ => ∅))
  refine ⟨fun n m Γ a b X => tryAll n m Γ a b X (quads n),
    Polynomial.X ^ 4 * (p + Polynomial.X + Polynomial.X ^ 3), fun n m I U X hI hP => ?_⟩
  obtain ⟨i0, j0, k0, l0, hP0⟩ := hP
  -- correctness: any list containing a good quadruple yields a complete EFX allocation
  have hcorr : ∀ L : List (Fin n × Fin n × Fin n × Fin n), (i0, j0, k0, l0) ∈ L →
      IsCompleteEFX I.v ((tryAll n m I.graph U.a U.b X L).eval I.v) := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih =>
      intro hq
      simp only [tryAll, List.foldr_cons] at ih ⊢
      simp only [OracleProg.eval_bind]
      by_cases hqe : q = (i0, j0, k0, l0)
      · subst hqe
        rw [OracleProg.eval_limit_of_le _ _ _ (hA n m I U X _ _ _ _ hI hP0).2]
        simp only [OracleProg.eval_bind, eval_verifyEFX, (hA n m I U X _ _ _ _ hI hP0).1,
          decide_true, if_true, OracleProg.eval_ret]
      · have hL : (i0, j0, k0, l0) ∈ L := by
          rcases List.mem_cons.1 hq with h | h
          · exact absurd h.symm hqe
          · exact h
        cases hr : (OracleProg.limit (p.eval (n + m))
            (A n m I.graph U.a U.b X q.1 q.2.1 q.2.2.1 q.2.2.2)).eval I.v with
        | none => exact ih hL
        | some Y =>
          simp only [OracleProg.eval_bind, eval_verifyEFX]
          by_cases hY : IsCompleteEFX I.v Y
          · simp [hY]
          · simp only [hY, decide_false, Bool.false_eq_true, if_false]; exact ih hL
  -- cost: each candidate costs at most `p + verification`
  have hver : (n + n * (n * m)) ≤ (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℕ).eval (n + m) := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
    have : n * (n * m) ≤ (n + m) ^ 3 := by
      calc n * (n * m) ≤ (n + m) * ((n + m) * (n + m)) := by
            gcongr <;> omega
        _ = (n + m) ^ 3 := by ring
    omega
  have hcost : ∀ L : List (Fin n × Fin n × Fin n × Fin n),
      (tryAll n m I.graph U.a U.b X L).queries I.v ≤
        L.length * (p.eval (n + m) + (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℕ).eval (n + m)) := by
    intro L
    induction L with
    | nil => simp [tryAll]
    | cons q L ih =>
      simp only [tryAll, List.foldr_cons] at ih ⊢
      simp only [OracleProg.queries_bind, List.length_cons]
      have hl := OracleProg.queries_limit_le I.v (p.eval (n + m))
        (A n m I.graph U.a U.b X q.1 q.2.1 q.2.2.1 q.2.2.2)
      cases hr : (OracleProg.limit (p.eval (n + m))
          (A n m I.graph U.a U.b X q.1 q.2.1 q.2.2.1 q.2.2.2)).eval I.v with
      | none =>
        simp only; nlinarith
      | some Y =>
        simp only [OracleProg.queries_bind, queries_verifyEFX]
        split_ifs <;> (try simp only [OracleProg.queries_ret]) <;> nlinarith
  refine ⟨hcorr _ (hmem n i0 j0 k0 l0), ?_⟩
  refine le_trans (hcost _) ?_
  rw [hquads]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add]
  have h4 : n * (n * (n * n)) ≤ (n + m) ^ 4 := by
    calc n * (n * (n * n)) ≤ (n + m) * ((n + m) * ((n + m) * (n + m))) := by gcongr <;> omega
      _ = (n + m) ^ 4 := by ring
  exact Nat.mul_le_mul h4 (by omega)

lemma PolyTimeEFXFrom.toFour (h : PolyTimeEFXFrom P) :
    PolyTimeEFXFrom4 (fun n m I U X _ _ _ _ => P n m I U X) := by
  obtain ⟨A, p, hA⟩ := h
  exact ⟨fun n m Γ a b X _ _ _ _ => A n m Γ a b X, p, fun n m I U X _ _ _ _ hI hP => hA n m I U X hI hP⟩

end Combinators

end EFXMultigraph


