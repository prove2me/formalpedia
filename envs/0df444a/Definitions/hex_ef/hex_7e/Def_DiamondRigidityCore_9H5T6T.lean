-- Prove2me | Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
-- name    : DiamondRigidityCore_9H5T6T
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T21:36:32.655714+00:00
-- url     : https://prove2.me/theorems/ef7e8268-e3ab-510f-a5d9-29f8f1cb5a56
-- title:
--   Core Lean 4 Definitions for Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hyperg
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids** (`ARR-2026-0SWCQ5PNK09H5T6T`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/DiamondRigidityCore.lean` ([AIRR.SCIENCE record `ARR-2026-0SWCQ5PNK09H5T6T`](https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean (definitions)

/-
  DiamondRigidityCore.lean
  Standalone, Mathlib-free Lean 4.36.0 formalization for Frontier F23:
  "Exact Extremal Rigidity and a Dimensional Phase Transition for
   Diamond-Saturated Families in Boolean Lattices and Hypergrids"

  Every public theorem is strictly constructive (depends only on standard core
  axioms [propext, Quot.sound] or zero axioms, zero Classical.choice, zero sorry)
  and compiles cleanly under `lean -DwarningAsError=true` and `lake build`.
-/

namespace DiamondRigidity

/-! ## Section 1: Abstract Posets, Diamond-Freeness, and Constructive Saturation -/

/-- An abstract partially ordered set. -/
structure Poset (α : Type) where
  le : α → α → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y

def Poset.lt {α : Type} (P : Poset α) (x y : α) : Prop :=
  P.le x y ∧ x ≠ y

def Poset.Incomp {α : Type} (P : Poset α) (x y : α) : Prop :=
  ¬ P.le x y ∧ ¬ P.le y x

/-- Four elements form an induced diamond `a < {b, c} < d` with `b ∥ c`. -/
def IsDiamond {α : Type} (P : Poset α) (a b c d : α) : Prop :=
  P.lt a b ∧ P.lt a c ∧ P.lt b d ∧ P.lt c d ∧ P.Incomp b c

/-- A family `F : α → Prop` is induced diamond-free. -/
def DiamondFree {α : Type} (P : Poset α) (F : α → Prop) : Prop :=
  ∀ a b c d, F a → F b → F c → F d → ¬ IsDiamond P a b c d

/--
  Constructive induced diamond-saturation in `U : α → Prop`:
  `F ⊆ U`, `F` is diamond-free, and for every missing `x ∈ U \ F`,
  `F ∪ {x}` contains an induced diamond `{a, b, c, d}`.
-/
def DiamondSaturated {α : Type} (P : Poset α) (U F : α → Prop) : Prop :=
  (∀ x, F x → U x) ∧
  DiamondFree P F ∧
  ∀ x, U x → ¬ F x →
    ∃ a b c d, (F a ∨ a = x) ∧ (F b ∨ b = x) ∧ (F c ∨ c = x) ∧ (F d ∨ d = x) ∧
      IsDiamond P a b c d

/-! ## Section 2: General Mixed Hypergrids `∏_{i=1}^n [t_i]` & Jump-Step Injection Theorem -/

/-- A point in `Nat^n` represented as a function `Fin n → Nat`. -/
abbrev GridPt (n : Nat) := Fin n → Nat

/-- Pointwise coordinate order on `Nat^n`. -/
def gridLe {n : Nat} (x y : GridPt n) : Prop :=
  ∀ i : Fin n, x i ≤ y i

theorem gridLe_refl {n : Nat} (x : GridPt n) : gridLe x x :=
  fun _ => Nat.le_refl _

theorem gridLe_trans {n : Nat} (x y z : GridPt n)
    (h1 : gridLe x y) (h2 : gridLe y z) : gridLe x z :=
  fun i => Nat.le_trans (h1 i) (h2 i)

theorem gridLe_antisymm {n : Nat} (x y : GridPt n)
    (h1 : gridLe x y) (h2 : gridLe y x) : x = y :=
  funext fun i => Nat.le_antisymm (h1 i) (h2 i)

def gridPoset (n : Nat) : Poset (GridPt n) where
  le := gridLe
  le_refl := gridLe_refl
  le_trans := gridLe_trans
  le_antisymm := gridLe_antisymm

/-- Constructive decidability of `gridLe x y`. -/
def decGridLe {n : Nat} (a b : GridPt n) : Decidable (gridLe a b) :=
  let rec go : (k : Nat) → (hk : k ≤ n) →
      Decidable (∀ j : Fin n, j.val < k → a j ≤ b j)
    | 0, _ => isTrue (fun _ h => absurd h (Nat.not_lt_zero _))
    | k + 1, hk =>
      match go k (Nat.le_of_succ_le hk) with
      | isFalse hn => isFalse fun h => hn (fun j hj => h j (Nat.lt_succ_of_lt hj))
      | isTrue hall =>
        let idx : Fin n := ⟨k, hk⟩
        if hle : a idx ≤ b idx then
          isTrue fun j hj => by
            by_cases hjk : j.val < k
            · exact hall j hjk
            · have : j = idx := Fin.ext (by show j.val = k; omega)
              rw [this]; exact hle
        else
          isFalse fun h => hle (h idx (Nat.lt_succ_self k))
  match go n (Nat.le_refl n) with
  | isTrue h => isTrue (fun j => h j j.isLt)
  | isFalse hn => isFalse (fun h => hn (fun j _ => h j))

/-- Membership in the finite mixed hypergrid `∏_{i=1}^n {0, ..., dims i - 1}`. -/
def InGrid {n : Nat} (dims : Fin n → Nat) (x : GridPt n) : Prop :=
  ∀ i : Fin n, x i < dims i

/-- The origin `0` of `Nat^n`. -/
def gridZero (n : Nat) : GridPt n := fun _ => 0

/-- Set coordinate `i` of `x` to value `r`, leaving all other coordinates unchanged. -/
def setCoord {n : Nat} (x : GridPt n) (i : Fin n) (r : Nat) : GridPt n :=
  fun j => if j.val = i.val then r else x j

/-- Constructive rank sum `∑_{i=0}^{n-1} f i`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-! ## Section 3: Pillar B Exact Counting Cores (Ivan-Jaffe Strengthening to `|F| ≥ n + 2`) -/

/-! ## Section 4: Infinite Birkhoff Broom Collapse (`sat*(O(B_k), D_2) = 3` for ALL `k ≥ 3`) -/

/--
  Downsets of the `k`-element broom poset `B_k` (`k ≥ 3`):
  a `(k - 2)`-chain `c_0 < ... < c_{k-3}` topped by two incomparable leaves `a, b`.
  The Birkhoff distributive lattice `O(B_k)` has rank `k` and `k + 2` elements:
  - `stem j` (`j : Fin (k - 1)`): the `k - 1` chain downsets `∅, {c_0}, ..., {c_0,...,c_{k-3}}`;
  - `leafA`: `stem (k-2) ∪ {a}`;
  - `leafB`: `stem (k-2) ∪ {b}`;
  - `topAB`: `B_k = stem (k-2) ∪ {a, b}`.
-/
inductive BroomDownset (k : Nat) where
  | stem (j : Fin (k - 1)) : BroomDownset k
  | leafA : BroomDownset k
  | leafB : BroomDownset k
  | topAB : BroomDownset k

def broomLe {k : Nat} : BroomDownset k → BroomDownset k → Prop
  | .stem j1, .stem j2 => j1.val ≤ j2.val
  | .stem _, .leafA => True
  | .stem _, .leafB => True
  | .stem _, .topAB => True
  | .leafA, .leafA => True
  | .leafA, .topAB => True
  | .leafB, .leafB => True
  | .leafB, .topAB => True
  | .topAB, .topAB => True
  | _, _ => False

theorem broomLe_refl {k : Nat} (x : BroomDownset k) : broomLe x x := by
  cases x <;> simp [broomLe]

theorem broomLe_trans {k : Nat} (x y z : BroomDownset k)
    (h1 : broomLe x y) (h2 : broomLe y z) : broomLe x z := by
  cases x <;> cases y <;> cases z <;> simp only [broomLe] at * <;> try trivial <;> try contradiction
  exact Nat.le_trans h1 h2

theorem broomLe_antisymm {k : Nat} (x y : BroomDownset k)
    (h1 : broomLe x y) (h2 : broomLe y x) : x = y := by
  cases x <;> cases y <;> simp only [broomLe] at * <;> try rfl <;> try contradiction
  exact congrArg BroomDownset.stem (Fin.ext (Nat.le_antisymm h1 h2))

def broomPoset (k : Nat) : Poset (BroomDownset k) where
  le := broomLe
  le_refl := broomLe_refl
  le_trans := broomLe_trans
  le_antisymm := broomLe_antisymm

/-- The 3-element top-anchored family `{leafA, leafB, topAB}` in `O(B_k)`. -/
def broomTop3 {k : Nat} : BroomDownset k → Prop
  | .stem _ => False
  | .leafA => True
  | .leafB => True
  | .topAB => True

/-! ## Section 5: Zero-Axiom Kernel-Certified 2D Non-Rigidity Witnesses (Theorem 1.2(c)) -/

/-- Boolean poset checker on finite encoded grids (0-axiom `rfl` certification!). -/
def pt2Le (p q : Nat × Nat) : Bool :=
  Nat.ble p.1 q.1 && Nat.ble p.2 q.2

def pt2Lt (p q : Nat × Nat) : Bool :=
  pt2Le p q && !(Nat.beq p.1 q.1 && Nat.beq p.2 q.2)

def pt2Incomp (p q : Nat × Nat) : Bool :=
  !(pt2Le p q) && !(pt2Le q p)

def hasDiamond2D (F : List (Nat × Nat)) : Bool :=
  F.any fun a =>
    F.any fun b =>
      F.any fun c =>
        F.any fun d =>
          pt2Lt a b && pt2Lt a c && pt2Lt b d && pt2Lt c d && pt2Incomp b c

def grid2DPoints (t1 t2 : Nat) : List (Nat × Nat) :=
  (List.range t1).flatMap fun x => (List.range t2).map fun y => (x, y)

def mem2D (p : Nat × Nat) (F : List (Nat × Nat)) : Bool :=
  F.any fun q => Nat.beq p.1 q.1 && Nat.beq p.2 q.2

def isDiamondSaturated2D (t1 t2 : Nat) (F : List (Nat × Nat)) : Bool :=
  (F.all fun p => decide (p.1 < t1) && decide (p.2 < t2)) &&
  !(hasDiamond2D F) &&
  (grid2DPoints t1 t2).all fun p =>
    if mem2D p F then true else hasDiamond2D (p :: F)

/-- Rooted non-chain, non-star extremal family `Y_{3,2}` of size `4 = R + 1` in `[3] × [2]`. -/
def Y32 : List (Nat × Nat) := [(0, 0), (1, 0), (1, 1), (2, 0)]

/-- Interior extremal family `I_{3,2}` of size `4 = R + 1` in `[3] × [2]` (neither `(0,0)` nor `(2,1)`). -/
def I32 : List (Nat × Nat) := [(1, 0), (2, 0), (0, 1), (1, 1)]

/-- Rooted jump-edge extremal family `J_{3,2}` of size `4 = R + 1` in `[3] × [2]`. -/
def J32 : List (Nat × Nat) := [(0, 0), (0, 1), (1, 1), (2, 0)]

/-- Anti-diagonal twisted extremal family `T_3` of size `5 = R + 1` in `[3] × [3]`. -/
def T3 : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0)]

/-- Interior extremal family `I_{3,3}` of size `5 = R + 1` in `[3] × [3]`. -/
def I33 : List (Nat × Nat) := [(1, 0), (2, 0), (0, 1), (0, 2), (1, 1)]

end DiamondRigidity


