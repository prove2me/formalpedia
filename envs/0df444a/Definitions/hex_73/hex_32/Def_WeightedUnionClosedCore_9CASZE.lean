-- Prove2me | Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE
-- name    : WeightedUnionClosedCore_9CASZE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T13:36:26.462689+00:00
-- url     : https://prove2.me/theorems/7332c375-6227-5b87-acba-94081219256c
-- title:
--   Core Lean 4 Definitions for Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition** (`ARR-2026-21G0J109ZB9CASZE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/WeightedUnionClosedCore.lean` ([AIRR.SCIENCE record `ARR-2026-21G0J109ZB9CASZE`](https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean (definitions)

/-!
# Frontier F21 — Sharp Thresholds for Weighted Union-Closed Set Systems
# Standalone, Mathlib-Free, Strictly Constructive Lean 4.36.0 Formalization

Formalizes the core structural, combinatorial, and algebraic theorems of:
  "Sharp Thresholds for Weighted Union-Closed Set Systems:
   The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition"

Zero Mathlib dependencies. Zero `sorry`. Strictly constructive axioms `[propext, Quot.sound]`
only across 100% of public theorems (zero `Classical.choice`). Compiles with `-DwarningAsError=true`.
-/

namespace WeightedUnionClosed

/-! ## Section 1: Abstract Join-Semilattice, Admissible Weights & Choquet Equivalence -/

/-- A join-semilattice structure (modeling `2^V` with set union `⊔` and subset order `a ⊑ b ↔ a ⊔ b = b`). -/
structure JoinSemilattice (α : Type) where
  join : α → α → α
  join_comm : ∀ a b, join a b = join b a
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_idem : ∀ a, join a a = a

/-- Partial order induced by a join-semilattice: `a ⊑ b` iff `a ⊔ b = b`. -/
def leJ {α : Type} (J : JoinSemilattice α) (a b : α) : Prop :=
  J.join a b = b

/-- A predicate (family of sets) is union-closed under `J`. -/
def IsUnionClosed {α : Type} (J : JoinSemilattice α) (F : α → Prop) : Prop :=
  ∀ a b, F a → F b → F (J.join a b)

/-- A nonnegative integer weight function `w : α → Nat` is Gowers-admissible if
    `min (w a) (w b) ≤ w (a ⊔ b)` for all `a, b`. -/
def IsAdmissible {α : Type} (J : JoinSemilattice α) (w : α → Nat) : Prop :=
  ∀ a b, min (w a) (w b) ≤ w (J.join a b)

/-- Superlevel set `{a : t ≤ w a}`. -/
def superlevel {α : Type} (w : α → Nat) (t : Nat) : α → Prop :=
  fun a => t ≤ w a

/-- Exact pointwise Choquet layer-cake decomposition for a finite increasing list of
    levels `prev < t_1 < ... < t_L`. -/
def layerSum (prev : Nat) (levels : List Nat) (x : Nat) : Nat :=
  match levels with
  | [] => 0
  | t :: ts => (if t ≤ x then t - prev else 0) + layerSum t ts x

/-- Helper: strictly increasing chain predicate. -/
def StrictChain (prev : Nat) : List Nat → Prop
  | [] => True
  | t :: ts => prev < t ∧ StrictChain t ts

/-! ## Section 2: Exact L-Level Lower Bound & Unified (L, R)-Level-Range Bounds -/

/-- Exact total weight of an `L`-level admissible weight from sorted positive weights `ts`
    and superlevel sizes `fs`, starting from previous level `prev`. -/
def totalWeight (prev : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (t, f) :: rest => (t - prev) * f + totalWeight t rest

/-- Maximum level-mass `M = max_j (t_j * f_j)`. -/
def maxLevelMass : List (Nat × Nat) → Nat
  | [] => 0
  | (t, f) :: rest => Nat.max (t * f) (maxLevelMass rest)

/-! ## Section 3: Universal Cloned-Gate Construction & Union-Closure Proofs -/

/-- Element cloning `A^(M)` on `U × Fin M`: a subset of `U × Fin M` belongs to the
    cloned family iff it is constant along the `Fin M` coordinate and its base slice lies in `A`. -/
def ClonedFamily {U : Type} (M : Nat) (A : (U → Bool) → Prop) : (U × Fin M → Bool) → Prop :=
  fun S => (∃ base : U → Bool, A base ∧ ∀ u i, S (u, i) = base u)

/-- Pointwise OR (set union) on boolean indicator functions. -/
def bUnion {V : Type} (S T : V → Bool) : V → Bool :=
  fun v => S v || T v

/-- Standard join-semilattice on `2^V` represented as `V → Bool`. -/
def subsetSemilattice (V : Type) : JoinSemilattice (V → Bool) where
  join := bUnion
  join_comm := fun a b => funext fun v => Bool.or_comm (a v) (b v)
  join_assoc := fun a b c => funext fun v => Bool.or_assoc (a v) (b v) (c v)
  join_idem := fun a => funext fun v => Bool.or_self (a v)

/-- Universal Gated Product Family `P(U, H, E_max)` on `V' = U ⊕ (U × E')`:
    A pair `(S : U → Bool, T : U → (E' → Bool))` belongs to `P` iff for every `u : U`:
    (1) `T u ∈ H`, and (2) `S u = true → T u = E_max`. -/
def GatedFamily {U E' : Type} (H : (E' → Bool) → Prop) (Emax : E' → Bool) :
    (Sum U (U × E') → Bool) → Prop :=
  fun X =>
    ∀ u : U,
      H (fun e => X (Sum.inr (u, e))) ∧
      (X (Sum.inl u) = true → (fun e => X (Sum.inr (u, e))) = Emax)

/-- Union-closure extension `B = A ∪ P ∪ {a ⊔ p | a ∈ A, p ∈ P}` of two union-closed families. -/
def UnionExt {α : Type} (J : JoinSemilattice α) (A P : α → Prop) : α → Prop :=
  fun x => A x ∨ P x ∨ ∃ a p, A a ∧ P p ∧ x = J.join a p

/-! ## Section 4: Exact Power-Mean Phase Transition & Structural Collapse (Regimes II & III) -/

/-- Support predicate of a weight function: `a ∈ supp(w)` iff `0 < w a`. -/
def inSupp {α : Type} (w : α → Nat) (a : α) : Prop := 0 < w a

/-- Regime II (`r ∈ (-∞, 0]`) Power-Mean Collapse:
    Let `M : Nat → Nat → Nat` model any mean `M_r` (`r ∈ (-∞, 0]`) via its three order properties:
    (1) Positivity on positive inputs: `0 < u → 0 < v → 0 < M u v`;
    (2) Strict betweenness above min: `0 < u → u < v → u < M u v` (and symmetrically `0 < v → v < u → v < M u v`);
    (3) Upper bounded by max and zero-annihilating: `M u v ≤ Nat.max u v` and `u = 0 ∨ v = 0 → M u v = 0`.
    Note: over `Nat`, we state the exact abstract order predicate `StrictMeanLe w M` using `Prop`
    so it applies verbatim to REAL power means `M_r : ℝ≥0 → ℝ≥0 → ℝ≥0` (no integer rounding needed!). -/
structure PowerMeanRel (W : Type) (leW : W → W → Prop) (ltW : W → W → Prop) (zeroW : W) where
  /-- `M_r(u, v) ≤ z` relation (avoids needing `ℝ` in Lean core!). -/
  meanLe : W → W → W → Prop
  pos_closure : ∀ u v z, ltW zeroW u → ltW zeroW v → meanLe u v z → ltW zeroW z
  strict_gt_left : ∀ u v, ltW zeroW u → ltW u v → ¬ meanLe u v u
  strict_gt_right : ∀ u v, ltW zeroW v → ltW v u → ¬ meanLe u v v
  max_implies_meanLe : ∀ u v z, leW u z → leW v z → meanLe u v z
  zero_left_meanLe : ∀ v z, leW zeroW z → meanLe zeroW v z
  zero_right_meanLe : ∀ u z, leW zeroW z → meanLe u zeroW z

/-- Bitmask sum over all `2^n` subsets of `Fin n`, split cleanly by membership of bit `k`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRange f m + f m

/-! ## Section 5: Exhaustive Constructive Axiom Audit (ALL Public Theorems!) -/

end WeightedUnionClosed


