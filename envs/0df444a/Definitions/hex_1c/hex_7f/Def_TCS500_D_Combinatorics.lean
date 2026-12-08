-- Prove2me | Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics
-- name    : TCS500_D_Combinatorics
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:29.422408+00:00
-- url     : https://prove2.me/theorems/1c7f92ce-43b7-58fb-9cdd-3dc44dd1a540
-- title:
--   TCS500 · Splay trees, extremal combinatorics and probability
-- statement:
--   Defines search-tree rotations and splay operations, extremal combinatorial quantities, and probability bounds for independent variables.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-6498, TCS-6508, TCS-7177, TCS-7290, TCS-7515, TCS-7516, TCS-7517, TCS-7518, TCS-7520, TCS-7521, TCS-7534.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Deviation.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Splay.lean

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Probability.Independence.Basic

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupD/Deviation.lean -/
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace TCS500.Full.D
noncomputable def feige : Prop := ∀ n : Nat, 0 < n → ∀ (Ω : Type) [MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ),
  (∀ i, Measurable (X i) ∧ Integrable (X i) μ ∧ (∀ᵐ ω ∂μ, 0 ≤ X i ω) ∧ (∫ ω, X i ω ∂μ) ≤ 1) →
  iIndepFun X μ → Real.exp (-1) ≤ μ.real {ω | (∑ i, X i ω) < (∑ i, ∫ z, X i z ∂μ) + 1}
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Extremal.lean -/
section
namespace TCS500.Full.D
open Filter
noncomputable section
open scoped BigOperators

/-- The common pairwise intersection may be empty. -/
def sunflower : Prop := ∀ r : Nat, 3 ≤ r → ∃ C : ℝ, 1 ≤ C ∧
  ∀ n k : Nat, 1 ≤ k → ∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, S.card = k) →
  C ^ k < F.card → ∃ (s : Fin r → Finset (Fin n)) (core : Finset (Fin n)),
  Function.Injective s ∧ (∀ i, s i ∈ F) ∧ ∀ i j, i ≠ j → s i ∩ s j = core

def balanceOrder : Prop := ∀ n : Nat, 2 ≤ n → ∀ rel : Fin n → Fin n → Prop,
  (∀ a, rel a a) → (∀ a b, rel a b → rel b a → a=b) → (∀ a b c, rel a b → rel b c → rel a c) →
  (∃ a b, ¬rel a b ∧ ¬rel b a) →
  let ext := fun L : Equiv.Perm (Fin n) => ∀ a b, a ≠ b → rel a b → L a < L b
  ∃ a b, ¬rel a b ∧ ¬rel b a ∧
    let e := countTrue ext
    let f := countTrue (fun L => ext L ∧ L a < L b)
    e ≤ 3*f ∧ 3*f ≤ 2*e

def monochrome (N n : Nat) (edge : Fin N → Fin N → Bool) :=
  ∃ (S : Finset (Fin N)) (color : Bool), S.card = n ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → edge i j = color

def ramseyN (n : Nat) : Nat := sInf {N | ∀ color, monochrome N n color}
/-- A submission specifies an independently specified real approximation, or none for divergence. -/
def ramseyBase (answer : Option ℝ) : Prop :=
  let converges := fun b : ℝ => Tendsto (fun n : Nat => (ramseyN n : ℝ) ^ (1/(n:ℝ))) atTop (nhds b)
  match answer with | none => ¬∃ b, converges b | some a => ∃ b, converges b ∧ |a-b| ≤ 1/100

def hadamard : Prop := ∀ n : Nat, 1 ≤ n → ∃ h : Fin (4*n) → Fin (4*n) → ℝ,
  (∀ i j, h i j = 1 ∨ h i j = -1) ∧ ∀ i j, ∑ k, h i k * h j k = if i=j then (4*(n:ℝ)) else (0:ℝ)

def rota : Prop := ∀ E n : Nat, 0 < n → ∀ ind : Finset (Fin E) → Prop,
  ind ∅ → (∀ a b, a ⊆ b → ind b → ind a) →
  (∀ a b, ind a → ind b → a.card < b.card → ∃ x ∈ b, x ∉ a ∧ ind (insert x a)) →
  (∀ a, ind a → a.card ≤ n) → ∀ row : Fin n → Finset (Fin E),
  (∀ i, (row i).card = n ∧ ind (row i)) → ∃ m : Fin n → Fin n → Fin E,
  (∀ i, Finset.univ.image (m i) = row i) ∧
  ∀ j, Function.Injective (fun i => m i j) ∧ ind (Finset.univ.image (fun i => m i j))

def capMax (n : Nat) := sSup {m : Nat | ∃ S : Finset (Fin n → ZMod 3), S.card=m ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z=0 → x=y ∧ y=z}

def capExponent (q : ℚ) : Prop := ∃ g : ℝ, |(q:ℝ)-g| ≤ 1/100 ∧
  Tendsto (fun n : Nat => Real.log (capMax n) / Real.log 3 / n) atTop (nhds g)

def nivat : Prop := ∀ A : Nat, 0 < A → ∀ c : Int × Int → Fin A,
  (∃ m n : Nat, 0 < m ∧ 0 < n ∧
    countTrue (fun f : Fin m → Fin n → Fin A => ∃ u v : Int, ∀ i j, f i j = c (u + i.val,v+j.val)) ≤ m*n) →
  ∃ u v : Int, (u≠0 ∨ v≠0) ∧ ∀ x y, c (x+u,y+v)=c (x,y)

def lonelyRunner : Prop := ∀ k : Nat, 1 ≤ k → ∀ v : Fin k → Nat,
  (∀ i, 0 < v i) → Function.Injective v → ∃ t : ℝ, 0 ≤ t ∧
  ∀ i (z : Int), 1/(k+1:ℝ) ≤ |t*(v i:ℝ)-(z:ℝ)|

end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Splay.lean -/
section
namespace TCS500.Full.D
inductive SearchTree where | nil | node (left : SearchTree) (key : Int) (right : SearchTree)
namespace SearchTree
def inorder : SearchTree → List Int | nil => [] | node l k r => l.inorder++[k]++r.inorder
def rooted (t : SearchTree) (x : Int) := ∃ l r, t=node l x r
inductive Ctx where | hole | left (c : Ctx) (p : Int) (r : SearchTree) | right (l : SearchTree) (p : Int) (c : Ctx)
def Ctx.put : Ctx → SearchTree → SearchTree
  | .hole,t => t | .left c p r,t => node (c.put t) p r | .right l p c,t => node l p (c.put t)
inductive Rot : SearchTree → SearchTree → Prop where
  | r (c : Ctx) (a b d) (x y) : Rot (c.put (node (node a x b) y d)) (c.put (node a x (node b y d)))
  | l (c : Ctx) (a b d) (x y) : Rot (c.put (node a x (node b y d))) (c.put (node (node a x b) y d))
inductive Lift (x : Int) : SearchTree → Nat → SearchTree → Prop where
  | zigR (a b d y) : Lift x (node (node a x b) y d) 1 (node a x (node b y d))
  | zigL (a b d y) : Lift x (node a y (node b x d)) 1 (node (node a y b) x d)
  | ll (c : Ctx) (a b h d y z) : Lift x (c.put (node (node (node a x b) y h) z d)) 2
      (c.put (node a x (node b y (node h z d))))
  | rr (c : Ctx) (a b h d y z) : Lift x (c.put (node a z (node b y (node h x d)))) 2
      (c.put (node (node (node a z b) y h) x d))
  | lr (c : Ctx) (a b h d y z) : Lift x (c.put (node (node a y (node b x h)) z d)) 2
      (c.put (node (node a y b) x (node h z d)))
  | rl (c : Ctx) (a b h d y z) : Lift x (c.put (node a z (node (node b x h) y d))) 2
      (c.put (node (node a z b) x (node h y d)))
inductive Serve (x : Int) : SearchTree → Nat → SearchTree → Prop where
  | done (t) : rooted t x → Serve x t 0 t
  | more {t u v a b} : Lift x t a u → Serve x u b v → Serve x t (a+b) v
inductive Execution (serve : Int → SearchTree → Nat → SearchTree → Prop) : SearchTree → List Int → Nat → Prop where
  | empty (t) : Execution serve t [] 0
  | next {t u x xs a b} : serve x t a u → Execution serve u xs b → Execution serve t (x::xs) (1+a+b)
def offline (x : Int) (t : SearchTree) (r : Nat) (u : SearchTree) :=
  ∃ p : List SearchTree, p.length=r ∧ (t::p).getLast?=some u ∧ (t::p).IsChain Rot ∧ rooted u x
def leftDepth : SearchTree → Nat | nil => 0 | node nil _ _ => 0 | node (node a k b) _ _ => 1+leftDepth (node a k b)
def rightDepth : SearchTree → Nat | nil => 0 | node _ _ nil => 0 | node _ _ (node a k b) => 1+rightDepth (node a k b)
inductive Deque : SearchTree → Nat → SearchTree → Prop where
  | insMin (t x) : (∀ y ∈ t.inorder, x<y) → Deque t 1 (node nil x t)
  | insMax (t x) : (∀ y ∈ t.inorder, y<x) → Deque t 1 (node t x nil)
  | delMin {t x r a} : (∀ y ∈ t.inorder, x≤y) → Serve x t a (node nil x r) → Deque t (1+t.leftDepth+a) r
  | delMax {t x l a} : (∀ y ∈ t.inorder, y≤x) → Serve x t a (node l x nil) → Deque t (1+t.rightDepth+a) l
inductive Work : SearchTree → Nat → Nat → Prop where
  | nil (t) : Work t 0 0
  | step {t u a m b} : Deque t a u → Work u m b → Work t (m+1) (a+b)
end SearchTree
open SearchTree
def splayOptimal := ∃ C : Nat, ∀ n ≥ 1, ∀ t u : SearchTree, t.inorder=(List.range n).map Int.ofNat →
  u.inorder=t.inorder → ∀ xs : List Int, (∀ x ∈ xs, x ∈ t.inorder) → ∀ a b,
  Execution Serve t xs a → Execution offline u xs b → a≤C*(b+n)
def dequeConjecture := ∃ C : Nat, ∀ t : SearchTree, t.inorder.Pairwise (· < ·) →
  ∀ m w, Work t m w → w≤C*(t.inorder.length+m)
end TCS500.Full.D
end


/-- The TCS-6498 predicate from this collection of definitions. -/
noncomputable def TCS500_D_Combinatorics := @TCS500.Full.D.splayOptimal


