-- Prove2me | Definitions.hex_7c.hex_6e.Def_werner_model
-- name    : werner_model
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:14:28.111292+00:00
-- url     : https://prove2.me/theorems/7c6ebfd6-8272-4e95-8bac-c6ba289b9f29
-- title:
--   Werner's type-theoretic model of ZFC ($M_{\mathrm{ZFC}}$)
-- source:
--   L. Bresolin, M. Mamino, Reflections on Trusting Lean, arXiv:2610.30433, https://arxiv.org/abs/2610.30433; companion code github.com/lrzbrsln/LeanPA (Definition 1 / §2 / Definition 4 as applicable)

import Mathlib.Tactic

/-!
# Werner's type-theoretic model of ZFC

The model `M_{ZFC_n}` of §2 of Bresolin--Mamino, *Reflections on Trusting Lean*
(arXiv:2610.30433), built à la Werner, *Sets in types, type in sets* (1997).
`SW` is the type of pre-sets; `SET` is its quotient by the extensional
equivalence relation `EXT`; `IN` is membership. On top of it are defined the
set-theoretic predicates used to interpret arithmetic: `is_zero`, `is_succ`,
`is_plus`, `is_mult`, `is_omega`, `is_number`, `is_real`, etc.
-/

namespace TrustingLean

universe u

/-- Pre-sets à la Werner: a set is a type `A : Type u` together with an `A`-indexed
family of pre-sets (its elements). -/
inductive SW : Type (u+1) where
| sup : (∀ A : Type u, (A → SW) → SW)

/-- Two pre-sets are equivalent iff they have the same elements. -/
def EXT (p q : SW) : Prop :=
  match p with
  | SW.sup A f =>
    match q with
    | SW.sup B g =>
       (∀a:A, ∃b:B, EXT (f a) (g b)) ∧
       (∀b:B, ∃a:A, EXT (f a) (g b))

/-- `p` is an element of `q` iff `p` is equivalent to an element of `q`. -/
def In' (p q : SW) : Prop :=
  match q with
  | SW.sup A f => ∃a:A, EXT p (f a)

theorem EXTRefl : ∀ (a : SW), EXT a a := by
  intro a
  induction a with
  | sup A f ih =>
    refine ⟨?_, ?_⟩
    . intro x; exact ⟨x, ih x⟩
    . intro x; exact ⟨x, ih x⟩

theorem EXTSymm : ∀ (x y : SW), EXT x y → EXT y x := by
  intro x
  induction x with
  | sup A f ihx =>
  intro y h
  cases y with
  | sup B g =>
    refine ⟨?_, ?_⟩
    . intro b
      obtain ⟨a, ha⟩ := h.2 b
      exact ⟨a, ihx a (g b) ha⟩
    . intro a
      obtain ⟨b, hb⟩ := h.1 a
      exact ⟨b, ihx a (g b) hb⟩

theorem EXTTrans : ∀ (x y z : SW), EXT x y → EXT y z → EXT x z := by
  intro x
  induction x with
  | sup A f ihx =>
  intro y z h1 h2
  cases y with
  | sup B g =>
  cases z with
  | sup C k =>
    refine ⟨?_, ?_⟩
    . intro a
      obtain ⟨b, hb⟩ := h1.1 a
      obtain ⟨c, hc⟩ := h2.1 b
      exact ⟨c, ihx a (g b) (k c) hb hc⟩
    . intro c
      obtain ⟨b, hb⟩ := h2.2 c
      obtain ⟨a, ha⟩ := h1.2 b
      exact ⟨a, ihx a (g b) (k c) ha hb⟩

theorem EXTEquiv : Equivalence EXT := by
  constructor
  exact EXTRefl
  intro x y; exact EXTSymm x y
  intro x y z; exact EXTTrans x y z

instance Sq : Setoid SW where
  r := EXT
  iseqv := EXTEquiv

/-- The type of sets: `SW` quotiented by extensional equivalence. -/
def SET := Quotient Sq

theorem InQ1 (x xx y yy : SW) (hx : EXT x xx) (hy : EXT y yy) : (In' x y) → (In' xx yy) := by
  cases x with
  | sup A f =>
  cases xx with
  | sup AA ff =>
  cases y with
  | sup B g =>
  cases yy with
  | sup BB gg =>
  intro h
  show ∃a:BB, EXT (SW.sup AA ff) (gg a)
  rw [In'] at h
  obtain ⟨b, hb⟩ := h
  have hxx : EXT (SW.sup AA ff) (SW.sup A f) := EXTSymm _ _ hx
  have h1 : EXT (SW.sup AA ff) (g b) := EXTTrans _ _ _ hxx hb
  obtain ⟨bb, hbb⟩ := hy.1 b
  exact ⟨bb, EXTTrans _ _ _ h1 hbb⟩

theorem InQ (x y xx yy : SW) (hx : x ≈ xx) (hy : y ≈ yy) : (In' x y) = (In' xx yy) := by
  apply propext
  constructor
  . exact InQ1 _ _ _ _ hx hy
  . exact InQ1 _ _ _ _ (EXTSymm _ _ hx) (EXTSymm _ _ hy)

/-- The membership relation between sets in `SET`. -/
def IN (x y : SET.{u}) : Prop :=
  Quotient.lift₂ In' InQ x y

/-- `x` is the empty set. -/
def is_zero (x : SET.{u}) : Prop := ∀z:SET.{u}, ¬(IN z x)

/-- `x` is the singleton set `{∅}`. -/
def is_one (x : SET.{u}) : Prop := ∀z:SET.{u}, (IN z x) ↔ (is_zero z)

/-- `x` is a subset of `y`. -/
def is_sub (x y : SET.{u}) : Prop := ∀z:SET.{u}, (IN z x) → (IN z y)

/-- `z` is the (unordered) pair `{x, y}`. -/
def is_pair (x y z : SET.{u}) : Prop := ∀a:SET.{u}, (IN a z) ↔ ((a = x) ∨ (a = y))

/-- `y` is the singleton `{x}`. -/
def is_single (x y : SET.{u}) : Prop := is_pair x x y

/-- `z` is the Kuratowski ordered pair `(x, y) = {{x}, {x, y}}`. -/
def is_couple (x y z : SET.{u}) : Prop :=
  ∃a, ∃b, (is_pair a b z) ∧ (is_single x a) ∧ (is_pair x y b)

/-- `z` is the cartesian product `x × y`. -/
def is_prod (x y z : SET.{u}) : Prop :=
  ∀ab, (IN ab z) ↔ (∃a, ∃b, (IN a x) ∧ (IN b y) ∧ (is_couple a b ab))

/-- `z` is the union `x ∪ y`. -/
def is_union (x y z : SET.{u}) : Prop :=
  ∀a, (IN a z) ↔ (IN a x) ∨ (IN a y)

/-- `z` is a tagged disjoint union of `x` and `y`. -/
def is_disj_union (x y z : SET.{u}) : Prop :=
  ∃x0, ∃y1, ∃v, ∃vv, ∃o, ∃oo, (is_union x0 y1 z)
                             ∧ (is_prod x vv x0)
                             ∧ (is_prod y oo y1)
                             ∧ (is_single v vv)
                             ∧ (is_single o oo)
                             ∧ (is_zero v) ∧ (is_one o)

/-- Two sets `x`, `y` have the same cardinality iff there is a set which is a
bijection from `x` to `y`. -/
def is_equicard (x y : SET.{u}) : Prop :=
  ∃P, ∃f, (is_prod x y P) ∧ (is_sub f P) ∧
          (∀a, (IN a x) → (∃!b, (IN b y) ∧ (∃c, (is_couple a b c) ∧ (IN c f)))) ∧
          (∀b, (IN b y) → (∃!a, (IN a x) ∧ (∃c, (is_couple a b c) ∧ (IN c f))))

/-- `y` is the successor `x ∪ {x}`. -/
def is_succ (x y : SET.{u}) : Prop := ∀a, (IN a y) ↔ ((IN a x) ∨ (a = x))

/-- A set is inductive if it contains the empty set and is closed for successor. -/
def is_inductive (N : SET.{u}) : Prop :=
  (∃e, (is_zero e) ∧ (IN e N)) ∧
  (∀n, ∃s, ((IN n N) → (IN s N)) ∧ (is_succ n s))

/-- The set `ω` is the intersection of all inductive sets. -/
def is_omega (ω : SET.{u}) : Prop :=
  (is_inductive ω) ∧ (∀N, (is_inductive N) → (is_sub ω N))

/-- A set is "a natural" iff it is a member of `ω`. -/
def is_natural (n : SET.{u}) : Prop :=
  ∃ω, (is_omega ω) ∧ (IN n ω)

/-- This is the relation that codes whether a set `x` is the finite Von Neumann
ordinal which corresponds to the natural `n`. -/
def is_number (n : ℕ) (x : SET.{u}) : Prop :=
  match n with
  | 0 => is_zero x
  | n+1 => ∃y, (is_number n y) ∧ (is_succ y x)

/-- `x + y = z` in the von Neumann naturals of the model. -/
def is_plus (x y z : SET.{u}) : Prop :=
  ∃u, (is_disj_union x y u) ∧ (is_equicard u z) ∧ (is_natural z)

/-- `x · y = z` in the von Neumann naturals of the model. -/
def is_mult (x y z : SET.{u}) : Prop :=
  ∃p, (is_prod x y p) ∧ (is_equicard p z) ∧ (is_natural z)

/-- `A` is a subset of `ω`, i.e. a set of naturals. -/
def is_sub_nat (A : SET.{u}) := ∃ω, (is_omega ω) ∧ (is_sub A ω)

/-- `A` is the set of von Neumann naturals satisfying the property `f : Set ℕ`. -/
def is_real (f : Set ℕ) (A : SET.{u}) :=
  (∀x, ((IN x A) ↔ (∃n, (is_number n x) ∧ (f n))))

end TrustingLean


