-- Prove2me | Definitions.hex_10.hex_eb.Def_davis_ends_tower_data
-- name    : davis_ends_tower_data
-- status  : Definition
-- author  : @ashivkum
-- created : 2026-12-11T21:10:16.924556+00:00
-- url     : https://prove2.me/theorems/10eb293c-f673-50c9-9aac-5cb316054b04
-- title:
--   Group towers, persistent paths, and bounded factor systems
-- statement:
--   A tower is an inverse sequence of groups with specified bonding homomorphisms. A ladder consists of two cofinal subsequences and interleaving homomorphisms whose two consecutive composites are bonding maps. A persistent path in a tower is a sequence of commuting-neighbor images of a fixed group $G$, jointly liftable arbitrarily far out and detected onto $G^{k+1}$ for unbounded $k$. All the vertex images survive in the detecting stage and the first one also survives in a single fixed early stage. The factor data for a second tower describe actions with unique fixed vertices for nontrivial homomorphic images of $G$, vertex stabilizers covered by labeled factor maps, and truncation that kills late factors. The capacity bound limits the number of independent $G$-coordinates onto which each factor can surject.
-- source:
--   Universal covers beyond the classical Davis end tower, section 3, The obstruction in the pro-category, and companion DavisEnds/Tower.lean, theorem no_ladder.

import Std

/-! Groups, inverse systems, cofinal ladders, path witnesses, and factor data used in the
persistent-path obstruction in section 3 of the accompanying research note. -/
namespace DavisEnds.Tower

universe u

structure GroupObj where
  Carrier : Type u
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

structure Hom (X Y : GroupObj.{u}) where
  toFun : X.Carrier → Y.Carrier
  map_one : toFun X.one = Y.one
  map_mul : ∀ x y, toFun (X.mul x y) = Y.mul (toFun x) (toFun y)
  map_inv : ∀ x, toFun (X.inv x) = Y.inv (toFun x)

def Hom.comp {X Y Z : GroupObj} (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  toFun x := g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_mul x y := by rw [f.map_mul, g.map_mul]
  map_inv x := by rw [f.map_inv, g.map_inv]

def Hom.id (X : GroupObj) : Hom X X where
  toFun x := x
  map_one := rfl
  map_mul _ _ := rfl
  map_inv _ := rfl

def power (G : GroupObj) (k : Nat) : GroupObj where
  Carrier := Fin k → G.Carrier
  one := fun _ => G.one
  mul x y := fun i => G.mul (x i) (y i)
  inv x := fun i => G.inv (x i)
  assoc a b c := funext fun i => G.assoc (a i) (b i) (c i)
  one_mul a := funext fun i => G.one_mul (a i)
  mul_one a := funext fun i => G.mul_one (a i)
  inv_mul a := funext fun i => G.inv_mul (a i)
  mul_inv a := funext fun i => G.mul_inv (a i)

structure System where
  obj : Nat → GroupObj.{u}
  bond : (i j : Nat) → i ≤ j → Hom (obj j) (obj i)
  bond_id : ∀ i x, (bond i i (Nat.le_refl i)).toFun x = x
  bond_comp : ∀ i j k (h : i ≤ j) (h' : j ≤ k) x,
    (bond i j h).toFun ((bond j k h').toFun x) =
      (bond i k (Nat.le_trans h h')).toFun x

/-- Cofinal subsequences need only be monotone in this implication. -/
structure Subsequence where
  atIndex : Nat → Nat
  mono : ∀ {m n}, m ≤ n → atIndex m ≤ atIndex n
  cofinal : ∀ i, ∃ n, i ≤ atIndex n

/-- A commuting interleaving after passing to cofinal subsequences. -/
structure Ladder (A B : System.{u}) where
  left : Subsequence
  right : Subsequence
  down : ∀ n, Hom (B.obj (right.atIndex n)) (A.obj (left.atIndex n))
  up : ∀ n, Hom (A.obj (left.atIndex (n+1))) (B.obj (right.atIndex n))
  down_up : ∀ n x, (down n).toFun ((up n).toFun x) =
    (A.bond _ _ (left.mono (Nat.le_succ n))).toFun x
  up_down : ∀ n x, (up n).toFun ((down (n+1)).toFun x) =
    (B.bond _ _ (right.mono (Nat.le_succ n))).toFun x

/-- A finite path through a later stage. Every vertex is detected at stage
`i`, its zeroth vertex is detected at the earlier fixed stage `base`, and the
whole path surjects to the independent coordinates through stage `i`. -/
structure PathWitness (A : System.{u}) (G : GroupObj.{u})
    (base i j k : Nat) (hb : base ≤ i) (h : i ≤ j) where
  pathGroup : GroupObj.{u}
  vertex : Nat → Hom G pathGroup
  adjacent : ∀ v, v < k → ∀ g g',
    pathGroup.mul ((vertex v).toFun g) ((vertex (v+1)).toFun g') =
    pathGroup.mul ((vertex (v+1)).toFun g') ((vertex v).toFun g)
  generated : ∀ (P : pathGroup.Carrier → Prop),
    P pathGroup.one →
    (∀ x y, P x → P y → P (pathGroup.mul x y)) →
    (∀ x, P x → P (pathGroup.inv x)) →
    (∀ v, v ≤ k → ∀ g, P ((vertex v).toFun g)) → ∀ x, P x
  realize : Hom pathGroup (A.obj j)
  detect : Hom (A.obj i) (power G (k+1))
  coordinate_surj : ∀ y, ∃ p,
    detect.toFun ((A.bond i j h).toFun (realize.toFun p)) = y
  vertex_survives : ∀ v, v ≤ k → ∃ g,
    (A.bond i j h).toFun (realize.toFun ((vertex v).toFun g)) ≠ (A.obj i).one
  anchor_survives : ∃ g,
    (A.bond base j (Nat.le_trans hb h)).toFun
      (realize.toFun ((vertex 0).toFun g)) ≠ (A.obj base).one

/-- The stage `base` is fixed before the length `k` is chosen. -/
def PersistentPaths (A : System.{u}) (G : GroupObj.{u}) : Prop :=
  ∃ base, ∀ k, ∃ threshold, ∀ i j, ∀ (hb : base ≤ i) (_ : threshold ≤ i)
    (h : i ≤ j), Nonempty (PathWitness A G base i j k hb h)

/-- Local algebraic inputs for a deletion tower. In the intended application
`Vertex` is the set of factor vertices in a Bass–Serre tree, and `includeAt`
identifies a conjugate of the indicated factor with its stabilizer. -/
structure FactorData (B : System.{u}) (G : GroupObj.{u}) where
  factor : Nat → GroupObj.{u}
  Vertex : Nat → Type u
  act : ∀ r, (B.obj r).Carrier → Vertex r → Vertex r
  action_mul : ∀ r x y v, act r ((B.obj r).mul x y) v = act r x (act r y v)
  unique_fixed : ∀ r (f : Hom G (B.obj r)), (∃ g, f.toFun g ≠ (B.obj r).one) →
    ∃ v, (∀ g, act r (f.toFun g) v = v) ∧
         ∀ w, (∀ g, act r (f.toFun g) w = w) → w = v
  label : ∀ r, Vertex r → Nat
  includeAt : ∀ r v, Hom (factor (label r v)) (B.obj r)
  lift_fixed : ∀ r v x, act r x v = v →
    ∃ y, (includeAt r v).toFun y = x
  delete_late : ∀ p r (h : p ≤ r) v, p < label r v → ∀ y,
    (B.bond p r h).toFun ((includeAt r v).toFun y) = (B.obj p).one

/-- A consequence of finite generation of each factor when `G` is finite
and nontrivial. The file FiniteQuotient provides the counting argument. -/
def CapacityBound (G : GroupObj.{u}) (H : Nat → GroupObj.{u}) (cap : Nat → Nat) : Prop :=
  ∀ h k (f : Hom (H h) (power G k)), (∀ y, ∃ x, f.toFun x = y) → k ≤ cap h
end DavisEnds.Tower


