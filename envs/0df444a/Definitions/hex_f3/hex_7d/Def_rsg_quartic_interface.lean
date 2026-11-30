-- Prove2me | Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
-- name    : rsg_quartic_interface
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-30T10:46:53.79221+00:00
-- url     : https://prove2.me/theorems/f37d69d3-26aa-5b4c-be00-d3efbc7af024
-- title:
--   Finite quartic reduction for Riemannian symmetric graphs
-- statement:
--   This interface defines the colored binary Cayley graph used in the fourth-root reduction, its quartic coefficient and guard tables, and the compatible witness and color-removal structures. These definitions support the finite construction in Theorem 5.2.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin

section

set_option autoImplicit false

namespace RSGPaper.BooleanMonomials

abbrev Bit := ZMod 2
abbrev Cube (k : ℕ) := Fin k → Bit
abbrev Coefficients (k : ℕ) := Finset (Fin k) → Bit

variable {k : ℕ}

def indicator (A : Finset (Fin k)) : Cube k := fun i => if i ∈ A then 1 else 0

def monomial (A : Finset (Fin k)) (x : Cube k) : Bit := ∏ i ∈ A, x i

def eval (coeff : Coefficients k) (x : Cube k) : Bit :=
  ∑ A : Finset (Fin k), coeff A * monomial A x

def derivative (j : Fin k) (c : Coefficients k) : Coefficients k := fun A =>
  if j ∈ A then 0 else c (insert j A)

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false

namespace RSGPaper.ChartTransporters

open RSGRecognition

theorem add_self {A : Type} [AddCommGroup A] [Module (ZMod 2) A] (a : A) : a + a = 0 := by
  have two : (2 : ZMod 2) = 0 := by decide
  rw [← two_smul (ZMod 2), two, zero_smul]

theorem add_cancel_right {A : Type} [AddCommGroup A] [Module (ZMod 2) A] (a b : A) :
    a + b + b = a := by rw [add_assoc, add_self, add_zero]

section Relation

variable {A : Type} [AddCommGroup A] [Module (ZMod 2) A]

end Relation

variable {d r : ℕ}

def chartAction (a : Pos d) (f : Profile d r) : Equiv.Perm (Pos d × Lab r) where
  toFun p := (p.1 + a, p.2 + f p.1)
  invFun p := (p.1 + a, p.2 + f (p.1 + a))
  left_inv p := by
    change (p.1 + a + a, p.2 + f p.1 + f (p.1 + a + a)) = p
    rw [add_cancel_right, add_cancel_right]
  right_inv p := by
    change (p.1 + a + a, p.2 + f (p.1 + a) + f (p.1 + a)) = p
    rw [add_cancel_right, add_cancel_right]

def perm {V : Type} (ch : BinaryChart V) (a : Pos ch.d) (f : Profile ch.d ch.r) : Equiv.Perm V :=
  ch.coord.trans ((chartAction a f).trans ch.coord.symm)

end RSGPaper.ChartTransporters

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalRigidity

open RSGRecognition

variable {t : ℕ}

def basisDir (j : Fin t) : Pos t := Pi.single j 1

theorem add_self (x : Pos t) : x + x = 0 := by
  have bit : ∀ b : ZMod 2, b + b = 0 := by decide
  exact funext fun j => bit (x j)

def overlap (S : Finset (Pos t)) (a : Pos t) : ℕ :=
  (S.filter (fun x => x + a ∈ S)).card

def IsolatedDirections (S : Finset (Pos t)) : Prop :=
  ∀ j a, overlap S a = overlap S (basisDir j) → a = basisDir j

end RSGPaper.ColorRemovalRigidity

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalGraph

open RSGRecognition
open ColorRemovalRigidity

structure Palette (U : Type) (c : ℕ) where
  color : U → U → Option (Fin c)
  symmetric : ∀ u v, color u v = color v u
  diagonal : ∀ u, color u u = none

abbrev Vertex (U : Type) (t : ℕ) := U × Bool × Pos t
abbrev Fiber (U : Type) := U × Bool

variable {U : Type} {c t : ℕ}

def fiber (x : Vertex U t) : Fiber U := (x.1,x.2.1)

def opposite (x : Vertex U t) : Fiber U := (x.1,!x.2.1)

def external (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t) : Prop :=
  x.2.1 = y.2.1 ∧ ∃ i, B.color x.1 y.1 = some i ∧ x.2.2 + y.2.2 ∈ S i

def graph (B : Palette U c) (S : Fin c → Finset (Pos t)) : SimpleGraph (Vertex U t) where
  Adj x y := fiber y = opposite x ∨ external B S x y
  symm := ⟨by
    intro x y edge
    rcases edge with internal | outside
    · left
      have base : y.1 = x.1 := congrArg (fun f : Fiber U => f.1) internal
      have side : y.2.1 = (!x.2.1) := congrArg (fun f : Fiber U => f.2) internal
      refine Prod.ext base.symm ?_
      change x.2.1 = (!y.2.1)
      rw [side, Bool.not_not]
    · right
      rcases outside with ⟨same,i,col,labels⟩
      exact ⟨same.symm,i,(B.symmetric _ _).trans col,by rwa [add_comm]⟩⟩
  loopless := ⟨by
    intro x edge
    rcases edge with internal | outside
    · have impossible : x.2.1 = (!x.2.1) := congrArg (fun f : Fiber U => f.2) internal
      cases h : x.2.1 <;> simp [h] at impossible
    · rcases outside with ⟨_,i,h,_⟩
      rw [B.diagonal] at h
      contradiction⟩

variable [Fintype U]

end RSGPaper.ColorRemovalGraph

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalAutomorphisms

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} [Fintype U]
variable (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))

def baseGraph : SimpleGraph U where
  Adj u v := ∃ i, B.color u v = some i
  symm := ⟨by
    rintro u v ⟨i,edge⟩
    exact ⟨i,(B.symmetric v u).trans edge⟩⟩
  loopless := ⟨by
    rintro u ⟨i,edge⟩
    rw [B.diagonal] at edge
    cases edge⟩

end RSGPaper.ColorRemovalAutomorphisms

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalAction

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

def colored (B : Palette U c) : Subgroup (Equiv.Perm U) where
  carrier := {g | ∀ u v, B.color (g u) (g v) = B.color u v}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g allowedF allowedG u v
    exact (allowedF (g u) (g v)).trans (allowedG u v)
  inv_mem' := by
    intro f allowed u v
    have h := allowed (f.symm u) (f.symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

theorem undoSide (s flipSide : Bool) : ((s ^^ flipSide) ^^ flipSide) = s := by
  cases s <;> cases flipSide <;> rfl

def action (π : Equiv.Perm U) (flipSide : Bool) (shift : Bool → Pos t) :
    Equiv.Perm (Vertex U t) where
  toFun x := (π x.1, x.2.1 ^^ flipSide, x.2.2 + shift x.2.1)
  invFun y := (π.symm y.1, y.2.1 ^^ flipSide, y.2.2 + shift (y.2.1 ^^ flipSide))
  left_inv x := by
    rcases x with ⟨u,s,x⟩
    change (π.symm (π u), (s ^^ flipSide) ^^ flipSide,
      x + shift s + shift ((s ^^ flipSide) ^^ flipSide)) = (u,s,x)
    rw [Equiv.symm_apply_apply, undoSide, add_assoc, add_self, add_zero]
  right_inv x := by
    rcases x with ⟨u,s,x⟩
    change (π (π.symm u), (s ^^ flipSide) ^^ flipSide,
      x + shift (s ^^ flipSide) + shift (s ^^ flipSide)) = (u,s,x)
    rw [Equiv.apply_symm_apply, undoSide, add_assoc, add_self, add_zero]

theorem action_parameters [Nonempty U] {π σ : Equiv.Perm U} {b c : Bool}
    {f g : Bool → Pos t} (equal : action π b f = action σ c g) :
    π = σ ∧ b = c ∧ f = g := by
  obtain ⟨root⟩ := (inferInstance : Nonempty U)
  have observations (u : U) (side : Bool) :
      (π u, side ^^ b, f side) = (σ u, side ^^ c, g side) := by
    have h := congrArg (fun p : Equiv.Perm (Vertex U t) => p (u,side,0)) equal
    simpa only [action, Equiv.coe_fn_mk, zero_add] using h
  refine ⟨Equiv.ext fun u => congrArg (fun x : Vertex U t => x.1) (observations u false), ?_, ?_⟩
  · have same := congrArg (fun x : Vertex U t => x.2.1) (observations root false)
    simpa using same
  · funext s
    exact congrArg (fun x : Vertex U t => x.2.2) (observations root s)

end RSGPaper.ColorRemovalAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.ColorRemovalGroup

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

theorem action_one :
    action (1 : Equiv.Perm U) false (fun _ => (0 : Pos t)) = 1 := by
  apply Equiv.ext
  rintro ⟨u,s,x⟩
  change (u,s ^^ false,x+0) = (u,s,x)
  simp

theorem action_mul (π σ : Equiv.Perm U) (a b : Bool) (f g : Bool → Pos t) :
    action π a f * action σ b g = action (π*σ) (b ^^ a) (fun s => g s + f (s ^^ b)) := by
  apply Equiv.ext
  rintro ⟨u,s,x⟩
  change (π (σ u),(s ^^ b) ^^ a,(x+g s)+f (s ^^ b)) =
    (π (σ u),s ^^ (b ^^ a),x+(g s+f (s ^^ b)))
  rw [Bool.xor_assoc, add_assoc]

theorem action_inv (π : Equiv.Perm U) (a : Bool) (f : Bool → Pos t) :
    (action π a f)⁻¹ = action π⁻¹ a (fun s => f (s ^^ a)) := by
  apply Equiv.ext
  intro x
  rfl

structure SideAction (t : ℕ) where
  swap : Bool
  offset : Bool → Pos t

namespace SideAction

variable {t : ℕ}

def on (a : SideAction t) (π : Equiv.Perm U) : Equiv.Perm (Vertex U t) :=
  action π a.swap a.offset

private def identity : SideAction t := ⟨false,0⟩

 def compose (a b : SideAction t) : SideAction t :=
  ⟨b.swap ^^ a.swap, fun s => b.offset s + a.offset (s ^^ b.swap)⟩

private def inverse (a : SideAction t) : SideAction t := ⟨a.swap,fun s => a.offset (s ^^ a.swap)⟩

private theorem faithful : Function.Injective (fun a : SideAction t => a.on (1 : Equiv.Perm Unit)) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ eq
  obtain ⟨_,rfl,rfl⟩ := action_parameters eq
  rfl

 theorem read_identity : identity.on (1 : Equiv.Perm U) = (1 : Equiv.Perm (Vertex U t)) :=
  action_one

 theorem read_compose (a b : SideAction t) (π σ : Equiv.Perm U) :
    (compose a b).on (π*σ) = a.on π * b.on σ := (action_mul π σ a.swap b.swap a.offset b.offset).symm

private theorem read_inverse (a : SideAction t) (π : Equiv.Perm U) :
    (inverse a).on π⁻¹ = (a.on π)⁻¹ := (action_inv π a.swap a.offset).symm

private theorem compose_unit (a b : SideAction t) :
    (compose a b).on (1 : Equiv.Perm Unit) = a.on 1 * b.on 1 := by
  simpa only [mul_one] using read_compose a b (1 : Equiv.Perm Unit) 1

private theorem inverse_unit (a : SideAction t) :
    (inverse a).on (1 : Equiv.Perm Unit) = (a.on 1)⁻¹ := by
  simpa only [inv_one] using read_inverse a (1 : Equiv.Perm Unit)

instance : Group (SideAction t) where
  one := identity
  mul := compose
  inv := inverse
  mul_assoc a b c := faithful (by
    change (compose (compose a b) c).on (1 : Equiv.Perm Unit) = (compose a (compose b c)).on 1
    simp only [compose_unit, mul_assoc])
  one_mul a := faithful (by
    change (compose identity a).on (1 : Equiv.Perm Unit) = a.on 1
    simp only [compose_unit, read_identity, one_mul])
  mul_one a := faithful (by
    change (compose a identity).on (1 : Equiv.Perm Unit) = a.on 1
    simp only [compose_unit, read_identity, mul_one])
  inv_mul_cancel a := faithful (by
    change (compose (inverse a) a).on (1 : Equiv.Perm Unit) = identity.on 1
    simp only [compose_unit, inverse_unit, read_identity, inv_mul_cancel])

def coordinates : SideAction t ≃ Bool × (Bool → Pos t) where
  toFun a := (a.swap,a.offset)
  invFun a := ⟨a.1,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (SideAction t) := Fintype.ofEquiv _ coordinates.symm

end SideAction

section Full

open ColorRemovalRigidity

variable [Fintype U] (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
variable (zero : ∀ i, 0 ∈ S i) (distinct : Function.Injective (fun i : Fin c => (S i).card))
variable (isolated : ∀ i, IsolatedDirections (S i))
variable (period : ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0)
variable (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)

end Full

end RSGPaper.ColorRemovalGroup

end

section

set_option autoImplicit false

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def dot (u v : Cube k) : Bit := ∑ i : Fin k, u i * v i

def direction (a : Cube k) (f : Cube k → Bit) (x : Cube k) : Bit := f (x+a) + f x

def scalar (a : Cube k) (f : Cube k → Cube k) (x : Cube k) : Bit :=
  dot a (f (x+a) + f x)

def coordinate (f : Cube k → Cube k) (j : Fin k) : Cube k → Bit := fun x => f x j

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

abbrev e (i : Fin k) : Cube k := indicator {i}

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def gradient (c : Coefficients k) (x : Cube k) : Cube k :=
  fun i => eval (derivative i c) x

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def dotLinear (a : Cube k) : Cube k →ₗ[Bit] Bit :=
  ∑ i, a i • LinearMap.proj i

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticDirectionSpan

open BooleanMonomials
open CubicGauge

abbrev Position (m : ℕ) := Cube m × Cube m × Bit

variable {m : ℕ}

def geometry : Set (Position m) := {p | p.2.2 = 1 ∧ dot p.1 p.2.1 = 1}

end RSGPaper.QuarticDirectionSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace RSGPaper.QuarticCayley

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {c : ℕ}

theorem double (x : V) : x+x = 0 := by
  calc
    _ = ((1 : ZMod 2)+1) • x := by rw [add_smul,one_smul]
    _ = 0 := by rw [show (1 : ZMod 2)+1 = 0 by decide,zero_smul]

theorem cancel_twice (a x : V) : a+(a+x) = x := by rw [← add_assoc,double,zero_add]

def palette (classify : V → Option (Fin c)) (loopless : classify 0 = none) : Palette V c where
  color x y := classify (x+y)
  symmetric x y := congrArg classify (add_comm x y)
  diagonal x := (congrArg classify (double x)).trans loopless

def translation (a : V) : Equiv.Perm V where
  toFun x := a+x
  invFun x := a+x
  left_inv := cancel_twice a
  right_inv := cancel_twice a

end RSGPaper.QuarticCayley

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem dot_right_add (u v z : Cube m) : dot u (v+z) = dot u v+dot u z := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

def pairing (a b : Position m) : Bit :=
  dot a.1 b.1 + dot a.2.1 b.2.1 + a.2.2 * b.2.2

def quadratic (a : Position m) : Position m :=
  (a.2.2 • a.2.1, a.2.2 • a.1, dot a.1 a.2.1)

def polar (a b : Position m) : Position m :=
  (a.2.2 • b.2.1 + b.2.2 • a.2.1,
    a.2.2 • b.1 + b.2.2 • a.1,
    dot a.1 b.2.1 + dot b.1 a.2.1)

def profile (M : Cube m →ₗ[Bit] Cube m) (a : Position m) : Position m :=
  quadratic a + (M a.2.1,M a.1,0)

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

def swapClear : Position m →ₗ[Bit] Position m where
  toFun x := (x.2.1,x.1,0)
  map_add' x y := by
    change (x.2.1+y.2.1,x.1+y.1,(0 : Bit)) = (x.2.1+y.2.1,x.1+y.1,(0 : Bit)+0)
    rw [add_zero]
  map_smul' t x := by
    change (t•x.2.1,t•x.1,(0 : Bit)) = (t•x.2.1,t•x.1,t•(0 : Bit))
    rw [smul_zero]

def explicitRow (θ : Position m →ₗ[Bit] Bit) : Position m →ₗ[Bit] Bit := θ.comp swapClear

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

def delta (a : A) (f : A → B) (x : A) : B := f (x+a) + f x

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticAffineDifference

open BooleanMonomials
open QuarticJointGuards

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem at_origin (f : A → B) (x y : A) :
    QuarticJointGuards.delta x (QuarticJointGuards.delta y f) 0 =
      f (x+y)+f x+(f y+f 0) := by
  simp [QuarticJointGuards.delta]

theorem applying (ℓ : B →ₗ[Bit] Bit) (f : A → B) (a x : A) :
    QuarticJointGuards.delta a (ℓ ∘ f) x = ℓ (QuarticJointGuards.delta a f x) := by
  simp [QuarticJointGuards.delta,map_add]

def linearPart (f : A → Bit)
    (vanishes : ∀ x y, QuarticJointGuards.delta x (QuarticJointGuards.delta y f) 0 = 0) : A →ₗ[Bit] Bit where
  toFun x := f x+f 0
  map_add' x y := by
    have h := vanishes x y
    rw [at_origin] at h
    have also : f (x+y)+f 0 + (f x+f y) = 0 := by
      calc
        _ = f (x+y)+f x+(f y+f 0) := by abel
        _ = _ := h
    calc
      _ = f x+f y := add_right_cancel (also.trans (QuarticCayley.double _).symm)
      _ = (f x+f 0)+(f y+f 0) := by
        calc
          _ = (f x+f y)+(f 0+f 0) := by rw [QuarticCayley.double,add_zero]
          _ = _ := by abel
  map_smul' t x := by
    change f (t•x)+f 0 = t • (f x+f 0)
    have bit : ∀ c : Bit, c = 0 ∨ c = 1 := by decide
    rcases bit t with rfl | rfl <;> simp [QuarticCayley.double]

end RSGPaper.QuarticAffineDifference

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticFirstCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {m : ℕ}

def uAxis (i : Fin m) : Position m := (e i,0,0)
def vAxis (i : Fin m) : Position m := (0,e i,0)
def wAxis (m : ℕ) : Position m := (0,0,1)

theorem pairing_add_right (x y z : Position m) : pairing x (y+z) = pairing x y+pairing x z := by
  change dot x.1 (y.1+z.1)+dot x.2.1 (y.2.1+z.2.1)+x.2.2*(y.2.2+z.2.2) = _
  simp only [dot_right_add,mul_add,pairing]
  abel

end RSGPaper.QuarticFirstCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNormalizeProfile

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

def centered {A B : Type} [Add A] [Add B] (f : A → B) (c x : A) : B := f (x+c)+f c

variable {k : ℕ}

end RSGPaper.QuarticNormalizeProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticFirstGuardRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

variable {m : ℕ}

inductive Output (m : ℕ) where
  | u (i : Fin m)
  | v (i : Fin m)
  | w

def row (m : ℕ) : Output m → Position m →ₗ[Bit] Bit
  | .u i => (LinearMap.proj i).comp (LinearMap.fst _ _ _)
  | .v i => (LinearMap.proj i).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  | .w => (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

def unitDirections (m : ℕ) : Set (Position m) :=
  Set.range uAxis ∪ Set.range vAxis ∪ {wAxis m}

end RSGPaper.QuarticFirstGuardRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.QuarticProductChart

open RSGRecognition

variable {I : Type} [Fintype I]

def addresses (width : I → ℕ) : (Σ i : I, Fin (width i)) ≃ Fin (∑ i, width i) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sigma,Fintype.card_fin])

def flatten (width : I → ℕ) : ((i : I) → Pos (width i)) ≃ Pos (∑ i, width i) where
  toFun x j := let k := (addresses width).symm j; x k.1 k.2
  invFun z i j := z (addresses width ⟨i,j⟩)
  left_inv x := by
    funext i j
    change (let k := (addresses width).symm (addresses width ⟨i,j⟩); x k.1 k.2) = _
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    funext j
    exact congrArg z ((addresses width).apply_symm_apply j)

abbrev Vertices (d r : I → ℕ) := (i : I) → Pos (d i) × Lab (r i)

def chart (d r : I → ℕ) : BinaryChart (Vertices d r) where
  d := ∑ i, d i
  r := ∑ i, r i
  coord := {
    toFun := fun x => (flatten d (fun i => (x i).1), flatten r (fun i => (x i).2))
    invFun := fun y i => ((flatten d).symm y.1 i,(flatten r).symm y.2 i)
    left_inv := by
      intro x
      funext i
      change ((flatten d).symm (flatten d (fun i => (x i).1)) i,
        (flatten r).symm (flatten r (fun i => (x i).2)) i) = x i
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    right_inv := by
      rintro ⟨a,b⟩
      change (flatten d ((flatten d).symm a),flatten r ((flatten r).symm b)) = (a,b)
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  }

end RSGPaper.QuarticProductChart

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.QuarticGraphSteps

open RSGPaper
open RSGRecognition

abbrev Bit := ZMod 2
abbrev Channel := Fin 7
abbrev Factor := (Channel × Bool) ⊕ Bool

abbrev primary (j : Channel) (second : Bool) : Factor := .inl (j,second)
abbrev marker : Factor := .inr false
abbrev parity : Factor := .inr true

abbrev width (d : Channel → ℕ) : Factor → ℕ
  | .inl (j,_) => d j
  | .inr _ => 1

abbrev Positions (d : Channel → ℕ) := (i : Factor) → Pos (width d i)
abbrev Labels (r : Channel → ℕ) := (i : Factor) → Lab (width r i)
abbrev Vertex (d r : Channel → ℕ) := Positions d × Labels r

variable {d r : Channel → ℕ}

/-- The geometry of either primary copy changes only that copy. -/
def primaryGeometry (j : Channel) (second : Bool) (a : Pos (d j)) : Positions d :=
  Pi.single (primary j second) a

/-- A binary geometry changes only its own position. -/
def binaryGeometry (extra : Bool) : Positions d := Pi.single (.inr extra) 1

/-- A clause changes all seven first copies. -/
def clause (a : (j : Channel) → Pos (d j)) : Positions d
  | .inl (j,false) => a j
  | .inl (_,true) => 0
  | .inr _ => 0

/-- A comparison changes both copies of its channel and the marker. -/
def comparison (j : Channel) (a : Pos (d j)) : Positions d :=
  primaryGeometry j false a + primaryGeometry j true a + binaryGeometry false

/-- A guard changes one primary copy and the marker, with a parity adjustment. -/
def guard (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (second : Bool) (a : Pos (d j)) : Positions d :=
  primaryGeometry j second a + binaryGeometry false + (high j a) • binaryGeometry true

def character (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) : Positions d →ₗ[Bit] Bit where
  toFun p := (∑ j, (high j (p (primary j false)) + high j (p (primary j true)))) +
    p marker (0 : Fin 1) + p parity (0 : Fin 1)
  map_add' a b := by
    simp only [Pi.add_apply,map_add]
    have sums : (∑ j, (high j (a (primary j false)) + high j (b (primary j false)) +
        (high j (a (primary j true)) + high j (b (primary j true))))) =
        (∑ j, (high j (a (primary j false)) + high j (a (primary j true)))) +
        (∑ j, (high j (b (primary j false)) + high j (b (primary j true)))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by abel)
    rw [sums]
    abel
  map_smul' c a := by
    have binary : ∀ c : Bit, c = 0 ∨ c = 1 := by decide
    rcases binary c with rfl | rfl <;> simp [map_zero]

theorem character_primary (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit)
    (j : Channel) (second : Bool) (a : Pos (d j)) :
    character high (primaryGeometry j second a) = high j a := by
  change (∑ k, (high k (primaryGeometry j second a (primary k false)) +
    high k (primaryGeometry j second a (primary k true)))) +
    primaryGeometry j second a marker (0 : Fin 1) +
    primaryGeometry j second a parity (0 : Fin 1) = _
  unfold primaryGeometry
  have marker_ne : marker ≠ primary j second := by simp [marker,primary]
  have parity_ne : parity ≠ primary j second := by simp [parity,primary]
  rw [Pi.single_eq_of_ne marker_ne,Pi.single_eq_of_ne parity_ne]
  simp only [Pi.zero_apply,add_zero]
  rw [Finset.sum_eq_single j]
  · cases second <;> simp [primary,Pi.single_eq_of_ne]
  · intro k _ ne
    have different (copy : Bool) : primary k copy ≠ primary j second := by
      intro eq
      exact ne (congrArg Prod.fst (Sum.inl.inj eq))
    rw [Pi.single_eq_of_ne (different false),Pi.single_eq_of_ne (different true)]
    simp only [map_zero,add_zero]
  · simp

theorem character_binary (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (extra : Bool) :
    character high (binaryGeometry extra) = 1 := by
  have different (j : Channel) (copy : Bool) : primary j copy ≠ (.inr extra : Factor) := by
    simp [primary]
  have zeros (j : Channel) (copy : Bool) : binaryGeometry (d := d) extra (primary j copy) = 0 :=
    Pi.single_eq_of_ne (different j copy) _
  change (∑ j, (high j (binaryGeometry extra (primary j false)) +
    high j (binaryGeometry extra (primary j true)))) +
    binaryGeometry (d := d) extra marker (0 : Fin 1) +
    binaryGeometry (d := d) extra parity (0 : Fin 1) = 1
  simp only [zeros,map_zero,add_zero,Finset.sum_const_zero,zero_add]
  cases extra <;> simp [binaryGeometry,marker,parity,Pi.single_eq_of_ne]

theorem character_clause (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit)
    (a : (j : Channel) → Pos (d j)) (high_one : ∀ j, high j (a j) = 1) :
    character high (clause a) = 1 := by
  change (∑ j, (high j (a j) + high j 0)) + (0 : Bit) + 0 = 1
  simp only [map_zero,high_one,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  decide

theorem character_comparison (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit)
    (j : Channel) (a : Pos (d j)) : character high (comparison j a) = 1 := by
  simp only [comparison,map_add,character_primary,character_binary,QuarticCayley.double,zero_add]

theorem character_guard (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit)
    (j : Channel) (second : Bool) (a : Pos (d j)) : character high (guard high j second a) = 1 := by
  simp only [guard,map_add,character_primary,character_binary,map_smul,smul_eq_mul,mul_one]
  rw [add_right_comm,QuarticCayley.double,zero_add]

end RSGPaper.QuarticGraphSteps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticGraphColors

open RSGPaper
open RSGRecognition
open QuarticGraphSteps

variable {d r : Channel → ℕ}

/-- An edge color records its position step and the selected label rows. -/
inductive Step (d : Channel → ℕ) where
  | primary (channel : Channel) (second : Bool) (a : Pos (d channel))
  | binary (extra : Bool)
  | clause (a : (j : Channel) → Pos (d j))
  | comparison (channel : Channel) (a : Pos (d channel))
  | guard (channel : Channel) (second : Bool) (a : Pos (d channel))

structure Rules (d r : Channel → ℕ) where
  high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit
  geometry : (j : Channel) → Set (Pos (d j))
  geometry_high : ∀ j a, a ∈ geometry j → high j a = 1
  clauses : Set ((j : Channel) → Pos (d j))
  clauses_high : ∀ a ∈ clauses, ∀ j, high j (a j) = 1
  comparisonRows : (j : Channel) → Pos (d j) → List (Lab (r j) →ₗ[Bit] Bit)
  guardRows : (j : Channel) → Bool → Pos (d j) → List ((Lab (r j) →ₗ[Bit] Bit) × Bit)

def position (R : Rules d r) : Step d → Positions d
  | .primary j copy a => primaryGeometry j copy a
  | .binary extra => binaryGeometry extra
  | .clause a => clause a
  | .comparison j a => comparison j a
  | .guard j copy a => guard R.high j copy a

def Valid (R : Rules d r) : Step d → Prop
  | .primary j _ a => a ∈ R.geometry j
  | .binary _ => True
  | .clause a => a ∈ R.clauses
  | .comparison _ a => a ≠ 0
  | .guard _ _ a => a ≠ 0

def rows (R : Rules d r) : Step d → Labels r → List Bit
  | .primary _ _ _, _ => []
  | .binary _, _ => []
  | .clause _, _ => []
  | .comparison j a, z => (R.comparisonRows j a).map fun ℓ =>
      ℓ (z (primary j false) + z (primary j true))
  | .guard j copy a, z => (R.guardRows j copy a).map fun row =>
      row.1 (z (primary j copy)) + row.2 * z marker (0 : Fin 1)

def Supported (R : Rules d r) (s : Step d) (z : Labels r) : Prop :=
  ∀ i, position R s i = 0 → z i = 0

theorem step_crosses (R : Rules d r) (s : Step d) (valid : Valid R s) :
    character R.high (position R s) = 1 := by
  cases s with
  | primary j copy a => exact (character_primary R.high j copy a).trans (R.geometry_high j a valid)
  | binary extra => exact character_binary R.high extra
  | clause a => exact character_clause R.high a (R.clauses_high a valid)
  | comparison j a => exact character_comparison R.high j a
  | guard j copy a => exact character_guard R.high j copy a

theorem step_nonzero (R : Rules d r) (s : Step d) (valid : Valid R s) : position R s ≠ 0 := by
  intro zero
  have one := step_crosses R s valid
  rw [zero,map_zero] at one
  exact zero_ne_one one

end RSGPaper.QuarticGraphColors

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.QuarticPalette

open QuarticGraphSteps
open QuarticGraphColors
open ColorRemovalGraph
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

abbrev Key (d : Channel → ℕ) := Positions d × List Bit

def Matches (R : Rules d r) (w : Vertex d r) (s : Step d) : Prop :=
  Valid R s ∧ position R s = w.1 ∧ Supported R s w.2

open Classical in
def rawColor (R : Rules d r) (w : Vertex d r) : Option (Key d) :=
  if h : ∃ s, Matches R w s then some (w.1,rows R h.choose w.2) else none

def colors (R : Rules d r) : Finset (Option (Key d)) :=
  (Finset.univ.image (rawColor R)).erase none

def colorIndex (R : Rules d r) (w : Vertex d r) (nonempty : rawColor R w ≠ none) : ↥(colors R) :=
  ⟨rawColor R w, Finset.mem_erase.mpr ⟨nonempty,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩⟩

def classify (R : Rules d r) (w : Vertex d r) : Option (Fin (Fintype.card ↥(colors R))) :=
  if nonempty : rawColor R w ≠ none then some (Fintype.equivFin _ (colorIndex R w nonempty))
  else none

theorem classify_zero (R : Rules d r) : classify R 0 = none := by
  have empty : rawColor R (0 : Vertex d r) = none := by
    rw [rawColor,dif_neg]
    rintro ⟨s,valid,position_zero,_⟩
    exact step_nonzero R s valid position_zero
  simp [classify,empty]

def palette (R : Rules d r) : Palette (Vertex d r) (Fintype.card ↥(colors R)) :=
  QuarticCayley.palette (classify R) (classify_zero R)

end RSGPaper.QuarticPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticPaletteGeometry

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction

variable {d r : Channel → ℕ}

abbrev Coordinates (d r : Channel → ℕ) := (i : Factor) → Pos (width d i) × Lab (width r i)

def assemble : Coordinates d r ≃ Vertex d r where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x := fun i => (x.1 i,x.2 i)
  left_inv x := funext fun i => Prod.eta _
  right_inv x := Prod.ext rfl rfl

end RSGPaper.QuarticPaletteGeometry

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticLabelAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

def comparisonForms (j : Channel) : Set (Lab (r j) →ₗ[Bit] Bit) :=
  {ℓ | ∃ a : Pos (d j), a ≠ 0 ∧ ℓ ∈ R.comparisonRows j a}

end RSGPaper.QuarticLabelAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.QuarticColoredChart

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

def chart (d r : Channel → ℕ) : BinaryChart (Vertex d r) :=
  let product := QuarticProductChart.chart (width d) (width r)
  ⟨product.d,product.r,assemble.symm.trans product.coord⟩

end RSGPaper.QuarticColoredChart

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticPrimaryLayout

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticLabelAction
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticFirstGuardRows

abbrev PrimaryLabel (data m : ℕ) := BooleanMonomials.Cube data × Position m × Position m

structure Layout (d r data m : ℕ) where
  position : Pos d ≃ₗ[Bit] Position m
  label : Lab r ≃ₗ[Bit] PrimaryLabel data m
  dataInput : Fin data ↪ Fin m

variable {d r data m : ℕ}

def high (L : Layout d r data m) : Pos d →ₗ[Bit] Bit := (row m .w).comp L.position.toLinearMap

def geometrySteps (L : Layout d r data m) : Set (Pos d) := L.position ⁻¹' geometry

theorem step_high (L : Layout d r data m) (a : Pos d) (allowed : a ∈ geometrySteps L) : high L a = 1 :=
  allowed.1

def pairingRow (a : Position m) : Position m →ₗ[Bit] Bit where
  toFun := pairing a
  map_add' := pairing_add_right a
  map_smul' c x := by
    have bit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rcases bit c with rfl | rfl <;> simp [pairing,dot]

def q₁ (data m : ℕ) : PrimaryLabel data m →ₗ[Bit] Position m :=
  (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)

def q₂ (data m : ℕ) : PrimaryLabel data m →ₗ[Bit] Position m :=
  (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

def dataRow (L : Layout d r data m) (i : Fin data) : Lab r →ₗ[Bit] Bit :=
  ((LinearMap.proj i).comp (LinearMap.fst _ _ _)).comp L.label.toLinearMap

def quadraticRow (L : Layout d r data m) (a : Position m) (which : Bool) : Lab r →ₗ[Bit] Bit :=
  ((pairingRow a).comp (if which then q₂ data m else q₁ data m)).comp L.label.toLinearMap

/-- Each comparison reads the two quadratic rows and the data row of a selected unit input. -/
def comparisonRows (L : Layout d r data m) (a : Pos d) : List (Lab r →ₗ[Bit] Bit) :=
  [quadraticRow L (L.position a) false,quadraticRow L (L.position a) true] ++
  (List.finRange data).filterMap (fun i => if L.position a = uAxis (L.dataInput i) then
    some (dataRow L i) else none)

section Channels

variable {D R T M : Channel → ℕ}

/-- The product rules with the actual dot-one geometry and comparison rows in each channel. -/
def rules (layout : (j : Channel) → Layout (D j) (R j) (T j) (M j))
    (clauses : Set ((j : Channel) → Pos (D j)))
    (clauseHigh : ∀ a ∈ clauses, ∀ j, high (layout j) (a j) = 1)
    (guards : (j : Channel) → Bool → Pos (D j) → List ((Lab (R j) →ₗ[Bit] Bit) × Bit)) : Rules D R where
  high j := high (layout j)
  geometry j := geometrySteps (layout j)
  geometry_high j := step_high (layout j)
  clauses := clauses
  clauses_high := clauseHigh
  comparisonRows j := comparisonRows (layout j)
  guardRows := guards

end Channels

end RSGPaper.QuarticPrimaryLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

abbrev Group := Fin 4
abbrev Pair := {p : Group × Group // p.1 < p.2}
abbrev Slot (side : ℕ) := Group → Fin side

/-- Core coordinates, selectors, and the two auxiliary field copies of each slice. -/
abbrev DataIndex (side : ℕ) := (Group × Fin (side+1)) ⊕ Pair ⊕ (Pair × Bool × Fin (side+1))

def dataGroup {side : ℕ} : DataIndex side → Group
  | .inl (group,_) => group
  | .inr (.inl p) => p.val.1
  | .inr (.inr (p,_,_)) => p.val.2

def realCoord {side : ℕ} (group : Group) (coord : Fin side) : DataIndex side :=
  .inl (group,coord.castSucc)

def tagCoord (side : ℕ) (group : Group) : DataIndex side := .inl (group,Fin.last side)

def selector {side : ℕ} (p : Pair) : DataIndex side := .inr (.inl p)

def auxiliary {side : ℕ} (p : Pair) (copy : Bool) (j : Fin (side+1)) : DataIndex side :=
  .inr (.inr (p,copy,j))

theorem pair_card : Fintype.card Pair = 6 := by decide

theorem slot_card (side : ℕ) : Fintype.card (Slot side) = side^4 := by
  simp [Slot,Group]

def dataWidth (side : ℕ) : ℕ := 16*(side+1)+6

theorem data_card (side : ℕ) : Fintype.card (DataIndex side) = dataWidth side := by
  simp [DataIndex,dataWidth,Fintype.card_sum,Fintype.card_prod,Group,pair_card]
  omega

def polarityTags (side : ℕ) : Finset (DataIndex side) :=
  ((Finset.univ : Finset Group).filter fun g => g.val < 3).image (tagCoord side)

def literalSupport {side : ℕ} (slot : Slot side) (negative : Bool) : Finset (DataIndex side) :=
  (Finset.univ.image fun g => realCoord g (slot g)) ∪ if negative then polarityTags side else ∅

def splitCube (n m : ℕ) : Cube (n+m) ≃ₗ[Bit] Cube n × Cube m where
  toFun x := (fun i => x (i.castAdd m),fun j => x (j.natAdd n))
  invFun x := Fin.addCases x.1 x.2
  left_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  right_inv x := by
    apply Prod.ext <;> funext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def oneCube : Cube 1 ≃ₗ[Bit] Bit where
  toFun x := x 0
  invFun x := fun _ => x
  left_inv x := by
    funext i
    have eq : i = 0 := Subsingleton.elim _ _
    rw [eq]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def positionWidth (m : ℕ) : ℕ := m+(m+1)

def positionEquiv (m : ℕ) : Cube (positionWidth m) ≃ₗ[Bit] Position m :=
  (splitCube m (m+1)).trans ((LinearEquiv.refl Bit (Cube m)).prodCongr
    ((splitCube m 1).trans ((LinearEquiv.refl Bit (Cube m)).prodCongr oneCube)))

def labelWidth (data m : ℕ) : ℕ := data+(positionWidth m+positionWidth m)

def labelEquiv (data m : ℕ) : Cube (labelWidth data m) ≃ₗ[Bit] PrimaryLabel data m :=
  (splitCube data (positionWidth m+positionWidth m)).trans ((LinearEquiv.refl Bit (Cube data)).prodCongr
    ((splitCube (positionWidth m) (positionWidth m)).trans ((positionEquiv m).prodCongr (positionEquiv m))))

abbrev fieldWidth (data : ℕ) : ℕ := data+(data+3)

abbrev nativeWidth (data : ℕ) : ℕ := fieldWidth data + (fieldWidth data + fieldWidth data)

abbrev firstWidth (side : ℕ) : ℕ := nativeWidth (dataWidth side)

def layout (side : ℕ) : Layout (positionWidth (firstWidth side))
    (labelWidth (dataWidth side) (firstWidth side)) (dataWidth side) (firstWidth side) where
  position := positionEquiv _
  label := labelEquiv _ _
  dataInput := ⟨fun i => ⟨i.val,i.isLt.trans_le (by unfold firstWidth nativeWidth fieldWidth; omega)⟩,
    fun _ _ eq => Fin.ext (congrArg (fun j : Fin (firstWidth side) => j.val) eq)⟩

end RSGPaper.QuarticChannelLayout

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticField

variable {F : Type} [Field F]

def cubicPolar (a b : F) : F := a * b * (a + b)

section Trace

variable [Finite F] [Algebra (ZMod 2) F]

local notation "trace" => Algebra.trace (ZMod 2) F

end Trace

end RSGPaper.QuarticField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondPolar

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

private theorem square_add (a b : F) : (a+b)^2 = a^2+b^2 := by
  calc
    _ = a^2+b^2+(a*b+a*b) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

private theorem expanded (a b : F) : cubicPolar a b = a^2*b+a*b^2 := by
  unfold cubicPolar
  ring

private theorem polar_swap (a b : F) : cubicPolar a b = cubicPolar b a := by
  unfold cubicPolar
  ring

private theorem polar_add (a b c : F) : cubicPolar (a+b) c = cubicPolar a c+cubicPolar b c := by
  rw [expanded,expanded a,expanded b,square_add]
  ring

private theorem scalar_cases (c : K) : c=0 ∨ c=1 := by revert c; decide

def fieldPolar : F →ₗ[K] F →ₗ[K] F where
  toFun a := {
    toFun := cubicPolar a
    map_add' := by
      intro b c
      rw [polar_swap a,polar_add,polar_swap b a,polar_swap c a]
    map_smul' := by
      intro c b
      rcases scalar_cases c with rfl | rfl <;> simp [cubicPolar]
  }
  map_add' a b := by
    apply DFunLike.ext
    intro c
    exact polar_add a b c
  map_smul' c a := by
    apply DFunLike.ext
    intro b
    rcases scalar_cases c with rfl | rfl <;> simp [cubicPolar]

def squarefreePart (linear : F →ₗ[K] F) (x : F) : F := x^3 + linear x

abbrev Dual (E : Type) [Field E] [Algebra K E] := Module.Dual K E

abbrev Position (E : Type) [Field E] [Algebra K E] := E × Dual E × E

abbrev Gradient (E : Type) [Field E] [Algebra K E] := Dual E × E × E

def secondProfile (linear : F →ₗ[K] F) (x : Position F) : Gradient F :=
  (x.2.1.comp (fieldPolar x.1),squarefreePart linear x.1 + x.2.2,0)

def secondPolar (a b : Position F) : Gradient F :=
  (a.2.1.comp (fieldPolar b.1) + b.2.1.comp (fieldPolar a.1),fieldPolar a.1 b.1,0)

end RSGPaper.QuarticSecondPolar

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticFieldCoordinates

open BooleanMonomials
open QuarticChannelLayout
open QuarticField

abbrev BinaryField (degree : ℕ) := GaloisField 2 degree

def basis (degree : ℕ) (positive : degree ≠ 0) : Module.Basis (Fin degree) Bit (BinaryField degree) :=
  Module.finBasisOfFinrankEq Bit (BinaryField degree) (GaloisField.finrank 2 positive)

def coordinates (degree : ℕ) (positive : degree ≠ 0) : Cube degree ≃ₗ[Bit] BinaryField degree :=
  (basis degree positive).equivFun.symm

def dualCoordinates (degree : ℕ) (positive : degree ≠ 0) :
    Cube degree ≃ₗ[Bit] Module.Dual Bit (BinaryField degree) :=
  (basis degree positive).dualBasis.equivFun.symm

def removeLinearCube (degree : ℕ) (positive : degree ≠ 0) : BinaryField degree →ₗ[Bit] BinaryField degree :=
  (basis degree positive).constr Bit (fun j => (basis degree positive j)^3)

end RSGPaper.QuarticFieldCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondProfile

open QuarticField
open QuarticSecondPolar
open QuarticFirstPolar

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

variable {m : ℕ}

/-- Transport the second quadratic profile from the field coordinates into the primary chart. -/
def native (P : QuarticDirectionSpan.Position m →ₗ[K] Position F)
    (embed : Gradient F →ₗ[K] QuarticDirectionSpan.Position m) (linear : F →ₗ[K] F)
    (x : QuarticDirectionSpan.Position m) : QuarticDirectionSpan.Position m := embed (secondProfile linear (P x))

end RSGPaper.QuarticSecondProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNativeSecond

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates

abbrev width (data : ℕ) := fieldWidth data
abbrev E (data : ℕ) := BinaryField (width data)

 theorem width_pos (data : ℕ) : width data ≠ 0 := by
  unfold width fieldWidth
  omega

def blocks (data : ℕ) : Cube (nativeWidth data) ≃ₗ[Bit] Cube (width data) × Cube (width data) × Cube (width data) :=
  (splitCube (width data) (width data+width data)).trans
    ((LinearEquiv.refl Bit (Cube (width data))).prodCongr (splitCube (width data) (width data)))

def positionFields (data : ℕ) : Cube (nativeWidth data) ≃ₗ[Bit] QuarticSecondPolar.Position (E data) :=
  (blocks data).trans ((coordinates _ (width_pos data)).prodCongr
    ((dualCoordinates _ (width_pos data)).prodCongr (coordinates _ (width_pos data))))

def outputFields (data : ℕ) : Cube (nativeWidth data) ≃ₗ[Bit] QuarticSecondPolar.Gradient (E data) :=
  (blocks data).trans ((dualCoordinates _ (width_pos data)).prodCongr
    ((coordinates _ (width_pos data)).prodCongr (coordinates _ (width_pos data))))

def projection (data : ℕ) :
    QuarticDirectionSpan.Position (nativeWidth data) →ₗ[Bit] QuarticSecondPolar.Position (E data) :=
  (positionFields data).toLinearMap.comp (LinearMap.fst _ _ _)

def embedding (data : ℕ) :
    QuarticSecondPolar.Gradient (E data) →ₗ[Bit] QuarticDirectionSpan.Position (nativeWidth data) :=
  (LinearMap.inl _ _ _).comp (outputFields data).symm.toLinearMap

def profile (data : ℕ) :=
  QuarticSecondProfile.native (projection data) (embedding data) (removeLinearCube _ (width_pos data))

end RSGPaper.QuarticNativeSecond

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticComplementPairs

open QuarticChannelLayout

def entries (p : Pair) : Finset Group := {p.val.1,p.val.2}

theorem entries_card (p : Pair) : (entries p).card = 2 := by
  have distinct : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  rw [entries,Finset.card_insert_of_notMem (by simpa using distinct),Finset.card_singleton]

def remaining (p : Pair) : Finset Group := Finset.univ \ entries p

theorem remaining_card (p : Pair) : (remaining p).card = 2 := by
  rw [remaining,Finset.card_sdiff_of_subset (Finset.subset_univ _),entries_card]
  decide

 theorem remaining_nonempty (p : Pair) : (remaining p).Nonempty :=
  Finset.card_pos.mp (by rw [remaining_card]; decide)

private theorem remaining_extremes (p : Pair) :
    (remaining p).min' (remaining_nonempty p) < (remaining p).max' (remaining_nonempty p) := by
  let S := remaining p
  let lo := S.min' (remaining_nonempty p)
  let hi := S.max' (remaining_nonempty p)
  have read (x : Group) (inside : x ∈ S) : lo ≤ x ∧ x ≤ hi :=
    ⟨Finset.min'_le S x inside,Finset.le_max' S x inside⟩
  have lo_in : lo ∈ S := Finset.min'_mem S _
  apply lt_of_le_of_ne (read lo lo_in).2
  intro equal
  have only : S ⊆ {lo} := by
    intro x inside
    have r := read x inside
    rw [← equal] at r
    exact Finset.mem_singleton.mpr (le_antisymm r.2 r.1)
  have card := Finset.card_le_card only
  change (remaining p).card ≤ ({lo} : Finset Group).card at card
  rw [remaining_card,Finset.card_singleton] at card
  omega

def opposite (p : Pair) : Pair :=
  ⟨((remaining p).min' (remaining_nonempty p),(remaining p).max' (remaining_nonempty p)),remaining_extremes p⟩

end RSGPaper.QuarticComplementPairs

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticSliceLayout

open QuarticChannelLayout
open QuarticComplementPairs

structure SliceTerm (side : ℕ) where
  allocation : Pair
  squared : Bool
  aux : Fin (side+1)
  left : Fin (side+1)
  right : Fin (side+1)
  deriving DecidableEq

instance (side : ℕ) : Fintype (SliceTerm side) := Fintype.ofEquiv
  (Pair × Bool × Fin (side+1) × Fin (side+1) × Fin (side+1))
    ⟨fun ⟨p,b,a,x,y⟩ => ⟨p,b,a,x,y⟩,fun t => (t.allocation,t.squared,t.aux,t.left,t.right),
      by rintro ⟨p,b,a,x,y⟩; rfl,by rintro ⟨p,b,a,x,y⟩; rfl⟩

variable {side : ℕ}

def leftCore (t : SliceTerm side) : DataIndex side := .inl ((opposite t.allocation).val.1,t.left)
def rightCore (t : SliceTerm side) : DataIndex side := .inl ((opposite t.allocation).val.2,t.right)

def sliceSupport (t : SliceTerm side) : Finset (DataIndex side) :=
  {selector t.allocation,auxiliary t.allocation t.squared t.aux,leftCore t,rightCore t}

def realSupport (slot : Slot side) : Finset (DataIndex side) := Finset.univ.image fun g => realCoord g (slot g)

end RSGPaper.QuarticSliceLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

def coreBasis (side : ℕ) := basis (side+1) (Nat.succ_ne_zero side)

def traceValue (term : SliceTerm side) : Bit :=
  let b := coreBasis side
  Algebra.trace Bit (BinaryField (side+1))
    (b term.aux * (if term.squared then (b term.left)^2 else b term.left) * b term.right)

def fixedQuartic (support : Finset (DataIndex side)) : Bit :=
  ∑ term : SliceTerm side, if sliceSupport term = support then traceValue term else 0

def realQuartic (weight : Slot side → Bit) (support : Finset (DataIndex side)) : Bit :=
  ∑ slot : Slot side, if realSupport slot = support then weight slot else 0

def fixedCubic (side : ℕ) (support : Finset (DataIndex side)) : Bit :=
  if support = polarityTags side then 1 else 0

def channelCoefficients (weight : Slot side → Bit) (support : Finset (DataIndex side)) : Bit :=
  fixedCubic side support + fixedQuartic support + realQuartic weight support

noncomputable def index (side : ℕ) : DataIndex side ≃ Fin (dataWidth side) :=
  Fintype.equivFinOfCardEq (data_card side)

def potential (weight : Slot side → Bit) : Coefficients (dataWidth side) :=
  fun support => channelCoefficients weight (support.map (index side).symm.toEmbedding)

end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticClauseBit

open RSGRecognition
open BooleanMonomials
open CubicGauge

variable {k : ℕ}

def excludeGroup (g : Fin k → Fin 4) (side : Fin 4) (x : Cube k) : Cube k :=
  fun i => if g i = side then 0 else x i

end RSGPaper.QuarticClauseBit

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

def project (keep : Fin k → Bool) : Cube k →ₗ[Bit] Cube k :=
  LinearMap.pi fun i => if keep i then LinearMap.proj i else 0

end RSGPaper.QuarticMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

abbrev U (side : ℕ) := Cube (firstWidth side)
abbrev Position (side : ℕ) := QuarticDirectionSpan.Position (firstWidth side)
abbrev Data (side : ℕ) := Cube (dataWidth side)

def group (side : ℕ) (i : Fin (dataWidth side)) : Group := dataGroup ((index side).symm i)

def literal {side : ℕ} (slot : Slot side) (negative : Bool) : Data side :=
  indicator ((literalSupport slot negative).map (index side).toEmbedding)

def keepFirst (side : ℕ) (i : Fin (firstWidth side)) : Bool :=
  if inside : i.val < dataWidth side then decide (group side ⟨i.val,inside⟩ = 0) else false

def mask (side : ℕ) : U side →ₗ[Bit] U side := QuarticMask.project (keepFirst side)

def dataField {side : ℕ} (x : Data side) : E (dataWidth side) :=
  coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)
    ((splitCube (dataWidth side) (dataWidth side+3)).symm (x,0))

def firstInput {side : ℕ} (x : Data side) : U side :=
  let j := dataField x
  let b := dataField (QuarticClauseBit.excludeGroup (group side) 0 x)
  let φ := removeLinearCube (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)
  (positionFields (dataWidth side)).symm
    (j,0,QuarticSecondPolar.squarefreePart φ j + QuarticSecondPolar.fieldPolar j b)

def a {side : ℕ} (x : Data side) : Position side := (firstInput x,0,1)
def b {side : ℕ} (x : Data side) : Position side := (firstInput x + mask side (firstInput x),0,0)

def firstProfile (side : ℕ) := QuarticFirstPolar.profile (mask side)

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticTripleGuard

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem direction_commute (a b : Cube k) (f : Cube k → Bit) :
    direction a (direction b f) = direction b (direction a f) := by
  funext x
  simp only [direction,add_assoc,add_comm a b]
  abel

def tripleCoefficients (c : Coefficients k) (i j l : Fin k) : Coefficients k :=
  derivative i (derivative j (derivative l c))

end RSGPaper.QuarticTripleGuard

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticTripleRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticTripleGuard

variable {m k : ℕ}

def linearRow (c : Coefficients k) (i j l : Fin k) : Cube k →ₗ[Bit] Bit :=
  ∑ q, tripleCoefficients c i j l {q} • LinearMap.proj q

def dataSlope (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k) (a x : Position m) : Bit :=
  dotLinear (P a) (QuarticJointGuards.delta a (fun p => gradient c (P p)) x)

def Constraint (M : Cube m →ₗ[Bit] Cube m) (P : Position m →ₗ[Bit] Cube k) (a : Position m)
    (ρ : Position m →ₗ[Bit] Bit) (constant : Bit) (c : Coefficients k) : Prop :=
  ∀ x, dataSlope P c a x + ρ (QuarticJointGuards.delta a (profile M) x) = constant + ρ (profile M a)

end RSGPaper.QuarticTripleRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

def read (side : ℕ) : Position side →ₗ[Bit] Data side :=
  LinearMap.pi fun i => (LinearMap.proj ((layout side).dataInput i)).comp (LinearMap.fst _ _ _)

def lift (side : ℕ) : Data side →ₗ[Bit] Position side :=
  (LinearMap.inl _ _ _).comp ((blocks (dataWidth side)).symm.toLinearMap.comp
    ((LinearMap.inl _ _ _).comp ((splitCube (dataWidth side) (dataWidth side+3)).symm.toLinearMap.comp
      (LinearMap.inl _ _ _))))

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticThirdDerivatives

open BooleanMonomials
open CubicGauge
open QuarticTripleGuard

variable {k : ℕ}

def mixed (f : Cube k → Bit) (a b c : Cube k) : Cube k → Bit := direction a (direction b (direction c f))

def value (f : Cube k → Bit) (a b c : Cube k) : Bit := mixed f a b c 0

theorem first_comm (f : Cube k → Bit) (a b c : Cube k) : value f a b c = value f b a c := by
  unfold value mixed
  rw [direction_commute a b (direction c f)]

theorem last_comm (f : Cube k → Bit) (a b c : Cube k) : value f a b c = value f a c b := by
  unfold value mixed
  rw [direction_commute b c f]

end RSGPaper.QuarticThirdDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticDataTensor

open BooleanMonomials
open CubicGauge
open QuarticThirdDerivatives

variable {k : ℕ}

def tensor (p : Coefficients k) (a b c : Cube k) : Cube k :=
  fun i => value (coordinate (gradient p) i) a b c

def HomogeneousBound (p : Coefficients k) : Prop := ∀ s, 4 < s.card → p s = 0

theorem tensor_comm_first (p : Coefficients k) (a b c : Cube k) :
    tensor p a b c = tensor p b a c := by
  funext i
  exact first_comm _ _ _ _

theorem tensor_comm_last (p : Coefficients k) (a b c : Cube k) :
    tensor p a b c = tensor p a c b := by
  funext i
  exact last_comm _ _ _ _

end RSGPaper.QuarticDataTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticSliceRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor

variable {side : ℕ}

abbrev Data (side : ℕ) := Cube (dataWidth side)
abbrev Potential (side : ℕ) := Coefficients (dataWidth side)

def QuarticEntries (p : Potential side) (weight : Slot side → Bit) : Prop :=
  ∀ T : Finset (DataIndex side), T.card = 4 →
    p (T.map (index side).toEmbedding) = channelCoefficients weight T

end RSGPaper.QuarticSliceRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticCanonicalData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData

variable {side : ℕ}

def profile (p : Coefficients (dataWidth side)) (x : Position side) : Data side :=
  gradient p (read side x)

end RSGPaper.QuarticCanonicalData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticFreeEntries

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead

variable {side : ℕ}

def IsReal : DataIndex side → Prop
  | .inl (_,i) => i.val < side
  | .inr _ => False

def weightOf (p : Potential side) (slot : Slot side) : Bit :=
  p ((realSupport slot).map (index side).toEmbedding)

end RSGPaper.QuarticFreeEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticFixedRows

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticTripleRows

variable {side : ℕ}

def triple (side : ℕ) (i j l : Fin (dataWidth side)) : Position side :=
  lift side (e i + e j + e l) + (0,0,1)

def row (i j l : Fin (dataWidth side)) : Position side →ₗ[Bit] Bit :=
  QuarticGuardRows.explicitRow ((linearRow (QuarticSliceCoefficients.potential 0) i j l).comp (read side))

def Constrained (p : Potential side) : Prop :=
  ∀ i j l : DataIndex side, ¬ IsReal i →
    dataGroup i ≠ dataGroup j → dataGroup i ≠ dataGroup l → dataGroup j ≠ dataGroup l →
    let I := index side i
    let J := index side j
    let L := index side l
    Constraint (mask side) (read side) (triple side I J L) (row I J L)
      ((QuarticSliceCoefficients.potential 0) {L,J,I}) p

end RSGPaper.QuarticFixedRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticAssignmentRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticDataTensor

variable {side : ℕ}

def realCubic (p : Potential side) : Potential side := by
  classical
  exact fun S => if S.card = 3 ∧ ∀ i ∈ S, IsReal ((index side).symm i) then p S else 0

def assignment (p : Potential side) (slot : Slot side) : Bit :=
  weightOf p slot + eval (realCubic p) (QuarticLiteralDirection.literal slot false)

end RSGPaper.QuarticAssignmentRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticCoreProjection

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceRead
open QuarticSliceCoefficients

variable {side : ℕ}

def hasCore : DataIndex side → Bool
  | .inl _ => true
  | .inr _ => false

def corePart (side : ℕ) : Data side →ₗ[Bit] Data side :=
  QuarticMask.project (fun i => hasCore ((index side).symm i))

def auxPart (side : ℕ) : Data side →ₗ[Bit] Data side :=
  LinearMap.id + corePart side

end RSGPaper.QuarticCoreProjection

end

section

set_option autoImplicit false
set_option maxHeartbeats 700000

noncomputable section

namespace RSGPaper.QuarticCoreHyperplane

open BooleanMonomials
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead

variable {side : ℕ}

def contracted (p : Potential side) (u : Data side) : Submodule Bit (Data side) :=
  Submodule.span Bit {z | ∃ b c, z = tensor p u b c}

end RSGPaper.QuarticCoreHyperplane

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticAuxSlope

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticCoreProjection
open QuarticDataTensor
open QuarticCoreHyperplane

variable {side : ℕ}

def measured (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) (x : Data side) : Bit :=
  ℓ (auxPart side (QuarticJointGuards.delta u (gradient p) x))

theorem double_measured (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) (b c : Data side) :
    QuarticJointGuards.delta b (QuarticJointGuards.delta c (measured p u ℓ)) 0 =
      ℓ (auxPart side (tensor p b c u)) := by
  let L := ℓ.comp (auxPart side)
  have push (f : Data side → Data side) (a : Data side) :
      QuarticJointGuards.delta a (L ∘ f) = L ∘ QuarticJointGuards.delta a f := by
    funext x
    exact QuarticAffineDifference.applying L f a x
  change QuarticJointGuards.delta b (QuarticJointGuards.delta c (L ∘ QuarticJointGuards.delta u (gradient p))) 0 = _
  rw [push,push]
  rfl

theorem vanishes (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit)
    (annihilates : ∀ y ∈ (contracted p u).map (auxPart side), ℓ y = 0) (b c : Data side) :
    QuarticJointGuards.delta b (QuarticJointGuards.delta c (measured p u ℓ)) 0 = 0 := by
  rw [double_measured,tensor_comm_last p b c u,tensor_comm_first p b u c]
  exact annihilates _ ⟨tensor p u b c,Submodule.subset_span ⟨b,c,rfl⟩,rfl⟩

def slope (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit)
    (annihilates : ∀ y ∈ (contracted p u).map (auxPart side), ℓ y = 0) : Data side →ₗ[Bit] Bit :=
  QuarticAffineDifference.linearPart (measured p u ℓ) (vanishes p u ℓ annihilates)

end RSGPaper.QuarticAuxSlope

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticAuxJoint

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead (Potential QuarticEntries)
open QuarticCoreProjection
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticAuxSlope
open QuarticLiteralDirection

variable {side : ℕ}

def model (side : ℕ) : Potential side := QuarticSliceCoefficients.potential 0

def auxiliarySpan (u : Data side) : Submodule Bit (Data side) :=
  (contracted (model side) u).map (auxPart side)

def Ann (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) : Prop :=
  ∀ v ∈ auxiliarySpan u, ℓ v = 0

def row (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) (annihilates : Ann u ℓ) : Position side →ₗ[Bit] Bit :=
  QuarticGuardRows.explicitRow ((slope (model side) u ℓ annihilates).comp (QuarticProjectedData.read side))

end RSGPaper.QuarticAuxJoint

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticSecondCorrection

open BooleanMonomials
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticSecondPolar

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

def polarRow (a : Position F) : Position F →ₗ[Bit] Gradient F where
  toFun := secondPolar a
  map_add' b c := by
    apply Prod.ext
    · apply DFunLike.ext
      intro z
      change a.2.1 (fieldPolar (b.1+c.1) z) + (b.2.1+c.2.1) (fieldPolar a.1 z) =
        (a.2.1 (fieldPolar b.1 z)+b.2.1 (fieldPolar a.1 z))+
        (a.2.1 (fieldPolar c.1 z)+c.2.1 (fieldPolar a.1 z))
      rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply]
      abel
    · apply Prod.ext
      · exact map_add (fieldPolar a.1) b.1 c.1
      · exact (add_zero (0 : F)).symm
  map_smul' t b := by
    change secondPolar a (t • b) = t • secondPolar a b
    have bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases bit t with rfl | rfl
    · rw [zero_smul,zero_smul]
      simp [secondPolar]
    · rw [one_smul,one_smul]

abbrev Native (data : ℕ) := QuarticDirectionSpan.Position (nativeWidth data)

def nativePolar (data : ℕ) (a : Native data) : Native data →ₗ[Bit] Native data :=
  (embedding data).comp ((polarRow (projection data a)).comp (projection data))

end RSGPaper.QuarticSecondCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticRootAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticColoredChart
open QuarticLabelAction
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

abbrev Profiles (d r : Channel → ℕ) := (i : Factor) → Pos (width d i) → Lab (width r i)

end RSGPaper.QuarticRootAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticProfileKernel

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

def readLabel (i : Factor) : Labels r →ₗ[Bit] Lab (width r i) := LinearMap.proj i

def markerLabel (r : Channel → ℕ) : Labels r →ₗ[Bit] Bit :=
  (LinearMap.proj (0 : Fin 1)).comp (readLabel marker)

def rowMaps (R : Rules d r) : Step d → List (Labels r →ₗ[Bit] Bit)
  | .primary _ _ _ => []
  | .binary _ => []
  | .clause _ => []
  | .comparison j a => (R.comparisonRows j a).map fun ℓ =>
      ℓ.comp (readLabel (primary j false)+readLabel (primary j true))
  | .guard j copy a => (R.guardRows j copy a).map fun rule =>
      rule.1.comp (readLabel (primary j copy))+rule.2 • markerLabel r

def labelDifference (p q : Positions d) : Profiles d r →ₗ[Bit] Labels r where
  toFun f i := f i (p i)+f i (q i)
  map_add' f g := by
    funext i
    change f i (p i)+g i (p i)+(f i (q i)+g i (q i)) =
      f i (p i)+f i (q i)+(g i (p i)+g i (q i))
    abel
  map_smul' b f := by
    funext i
    change b•f i (p i)+b•f i (q i) = b•(f i (p i)+f i (q i))
    rw [smul_add]

def kernel (R : Rules d r) : Submodule Bit (Profiles d r) where
  carrier := {f | ∀ s, Valid R s → ∀ p (ℓ : Labels r →ₗ[Bit] Bit), ℓ ∈ rowMaps R s →
    ℓ (labelDifference p (p+position R s) f) = 0}
  zero_mem' := by
    intro s _ p ℓ _
    rw [map_zero,map_zero]
  add_mem' := by
    intro f g hf hg s good p ℓ listed
    change ℓ (labelDifference p (p+position R s) (f+g)) = 0
    rw [map_add,map_add,hf s good p ℓ listed,hg s good p ℓ listed,add_zero]
  smul_mem' := by
    intro b f hf s good p ℓ listed
    change ℓ (labelDifference p (p+position R s) (b•f)) = 0
    rw [map_smul,map_smul,hf s good p ℓ listed,smul_zero]

def evaluate (f : Profiles d r) (p : Positions d) : Labels r := fun i => f i (p i)

def pureAut (f : Profiles d r) : Equiv.Perm (Vertex d r) where
  toFun x := (x.1,x.2+evaluate f x.1)
  invFun x := (x.1,x.2+evaluate f x.1)
  left_inv x := by
    apply Prod.ext
    · rfl
    · change x.2 + evaluate f x.1 + evaluate f x.1 = x.2
      rw [add_assoc,QuarticCayley.double,add_zero]
  right_inv x := by
    apply Prod.ext
    · rfl
    · change x.2 + evaluate f x.1 + evaluate f x.1 = x.2
      rw [add_assoc,QuarticCayley.double,add_zero]

end RSGPaper.QuarticProfileKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGenerators

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticRootAction
open QuarticProfileKernel
open QuarticLabelAction
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

def positionTranslation (a : Positions d) : Equiv.Perm (Vertex d r) :=
  QuarticCayley.translation (a,0)

end RSGPaper.QuarticGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticWitnessKernel

open QuarticGraphSteps
open QuarticRootAction
open QuarticProfileKernel
open QuarticGenerators

variable {d r : Channel → ℕ}

variable {s : Profiles d r}

def act (a : Positions d) (f : Profiles d r) : Equiv.Perm (Vertex d r) :=
  positionTranslation a * pureAut f

end RSGPaper.QuarticWitnessKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCanonicalProfiles

open BooleanMonomials
open CubicGauge
open QuarticRootAction
open QuarticPrimaryLayout
open QuarticGraphSteps (Channel Factor)
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSliceCoefficients

abbrev posWidth (side : ℕ) := positionWidth (firstWidth side)
abbrev labWidth (side : ℕ) := labelWidth (dataWidth side) (firstWidth side)
abbrev Label (side : ℕ) := PrimaryLabel (dataWidth side) (firstWidth side)

variable {side : ℕ}

def decode (f : Profile (posWidth side) (labWidth side)) (x : Position side) : Label side :=
  (layout side).label (f ((layout side).position.symm x))

def encode (f : Position side → Label side) (x : Pos (posWidth side)) : Lab (labWidth side) :=
  (layout side).label.symm (f ((layout side).position x))

def native (w : Slot side → Bit) (x : Position side) : Label side :=
  (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w) x,
    firstProfile side x,QuarticNativeSecond.profile (dataWidth side) x)

def primaryProfile (w : Slot side → Bit) : Profile (posWidth side) (labWidth side) := encode (native w)

def systemProfile (w : Channel → Slot side → Bit) :
    Profiles (fun _ => posWidth side) (fun _ => labWidth side)
  | .inl (j,_) => primaryProfile (w j)
  | .inr _ => id

end RSGPaper.QuarticCanonicalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondJoint

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSecondCorrection
open QuarticFirstPolar
open QuarticGuardRows
open QuarticJointGuards

def row {side : ℕ} (j : Data side) (ℓ : Position side →ₗ[Bit] Bit) : Position side →ₗ[Bit] Bit :=
  explicitRow (ℓ.comp (nativePolar (dataWidth side) (a j)))

end RSGPaper.QuarticSecondJoint

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticGuardTable

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticCanonicalProfiles
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis)
open QuarticProjectedData
open QuarticGraphSteps (Channel)

abbrev Clause (side : ℕ) := Channel → Option (Slot side × Bool)

variable {side : ℕ}

def clauseInput : Option (Slot side × Bool) → Data side
  | none => 0
  | some (slot,negative) => literal slot negative

def clauseDirections (c : Clause side) (j : Channel) : Pos (posWidth side) :=
  (layout side).position.symm (a (clauseInput (c j)))

def clauseSet (clauses : List (Clause side)) : Set (Channel → Pos (posWidth side)) :=
  {v | ∃ c ∈ clauses, v = clauseDirections c}

theorem clause_high (clauses : List (Clause side)) (v : Channel → Pos (posWidth side))
    (belongs : v ∈ clauseSet clauses) (j : Channel) : high (layout side) (v j) = 1 := by
  obtain ⟨c,_,rfl⟩ := belongs
  change ((layout side).position ((layout side).position.symm _)).2.2 = 1
  rw [LinearEquiv.apply_symm_apply]
  rfl

abbrev NativeRow (side : ℕ) := (Label side →ₗ[Bit] Bit) × Bit

def dataRow (ℓ : Data side →ₗ[Bit] Bit) : Label side →ₗ[Bit] Bit := ℓ.comp (LinearMap.fst _ _ _)
def firstRow (ℓ : Position side →ₗ[Bit] Bit) : Label side →ₗ[Bit] Bit :=
  ℓ.comp (q₁ (dataWidth side) (firstWidth side))
def secondRow (ℓ : Position side →ₗ[Bit] Bit) : Label side →ₗ[Bit] Bit :=
  ℓ.comp (q₂ (dataWidth side) (firstWidth side))

def package (r : NativeRow side) : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit :=
  (r.1.comp (layout side).label.toLinearMap,r.2)

def secondSupport (ℓ : Position side →ₗ[Bit] Bit) : Prop :=
  ∀ g : QuarticSecondPolar.Gradient (QuarticNativeSecond.E (dataWidth side)),
    g.2.2 = 0 → ℓ (QuarticNativeSecond.embedding (dataWidth side) g) = 0

def tripleDirection (i j l : DataIndex side) : Position side :=
  QuarticFixedRows.triple side (QuarticSliceCoefficients.index side i)
    (QuarticSliceCoefficients.index side j) (QuarticSliceCoefficients.index side l)

def tripleRecord (i j l : DataIndex side) : NativeRow side :=
  let I := QuarticSliceCoefficients.index side i
  let J := QuarticSliceCoefficients.index side j
  let L := QuarticSliceCoefficients.index side l
  let dir := tripleDirection i j l
  let ρ := QuarticFixedRows.row I J L
  (dataRow (dotLinear (read side dir))+firstRow ρ,
    QuarticSliceCoefficients.potential 0 {L,J,I}+ρ (firstProfile side dir))

inductive Request (clauses : List (Clause side)) (channel : Channel) (copy : Bool) :
    Position side → NativeRow side → Prop
  | firstScalar (x : Position side) :
      Request clauses channel copy x (firstRow (pairingRow x),pairing x (firstProfile side x))
  | secondScalar (x : Position side) :
      Request clauses channel copy x
        (secondRow (pairingRow x),pairing x (QuarticNativeSecond.profile (dataWidth side) x))
  | firstUnit (x : Position side) (unit : x ∈ unitDirections (firstWidth side))
      (i : QuarticFirstGuardRows.Output (firstWidth side))
      (annihilates : ∀ y, QuarticFirstGuardRows.row (firstWidth side) i (polar x y) = 0) :
      Request clauses channel copy x
        (firstRow (QuarticFirstGuardRows.row (firstWidth side) i),
          QuarticFirstGuardRows.row (firstWidth side) i (firstProfile side x))
  | firstPair (i j : Fin (firstWidth side)) (different : i ≠ j) :
      Request clauses channel copy (uAxis i+uAxis j)
        (firstRow (pairingRow (vAxis i+vAxis j)),pairing (vAxis i+vAxis j) (firstProfile side (uAxis i+uAxis j)))
  | secondUnit (x : Position side) (unit : x ∈ unitDirections (firstWidth side))
      (ℓ : Position side →ₗ[Bit] Bit) (annihilates : secondSupport ℓ) :
      Request clauses channel copy x (secondRow ℓ,0)
  | outsideData (x : Position side) (zero : read side x = 0) (i : Fin (dataWidth side)) :
      Request clauses channel copy x (dataRow (LinearMap.proj i),0)
  | withinGroup (i j : Fin (dataWidth side)) (same : group side i = group side j) :
      Request clauses channel copy (lift side (e j)) (dataRow (LinearMap.proj i),0)
  | mixedData (i j : Fin (dataWidth side)) (different : i ≠ j) :
      Request clauses channel copy (lift side (e i+e j)) (dataRow (dotLinear (e i+e j)),0)
  | fixedTriple (i j l : DataIndex side) (special : ¬ QuarticFreeEntries.IsReal i)
      (ij : dataGroup i ≠ dataGroup j) (il : dataGroup i ≠ dataGroup l) (jl : dataGroup j ≠ dataGroup l) :
      Request clauses channel copy (tripleDirection i j l) (tripleRecord i j l)
  | secondClause (c : Clause side) (inside : c ∈ clauses) (first : copy = false)
      (ℓ : Position side →ₗ[Bit] Bit) :
      Request clauses channel copy (a (clauseInput (c channel)))
        (secondRow ℓ+firstRow (QuarticSecondJoint.row (clauseInput (c channel)) ℓ),0)
  | auxiliaryClause (c : Clause side) (inside : c ∈ clauses) (first : copy = false)
      (slot : Slot side) (sign : Bool) (active : c channel = some (slot,sign))
      (ℓ : Data side →ₗ[Bit] Bit) (annihilates : QuarticAuxJoint.Ann (literal slot sign) ℓ) :
      Request clauses channel copy (a (literal slot sign))
        (dataRow (ℓ.comp (QuarticCoreProjection.auxPart side))+
          firstRow (QuarticAuxJoint.row (literal slot sign) ℓ annihilates),0)

 instance native_map_finite (side : ℕ) : Finite (Label side →ₗ[Bit] Bit) :=
  Finite.of_injective (fun f : Label side →ₗ[Bit] Bit => (f : Label side → Bit)) DFunLike.coe_injective

noncomputable def guardRows (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (dir : Pos (posWidth side)) : List ((Lab (labWidth side) →ₗ[Bit] Bit) × Bit) := by
  classical
  letI := Fintype.ofFinite (NativeRow side)
  exact (((Finset.univ : Finset (NativeRow side)).filter
    (Request clauses channel copy ((layout side).position dir))).toList).map package

def rules (clauses : List (Clause side)) :
    QuarticGraphColors.Rules (fun _ => posWidth side) (fun _ => labWidth side) :=
  QuarticPrimaryLayout.rules (fun _ => layout side) (clauseSet clauses) (clause_high clauses) (guardRows clauses)

end RSGPaper.QuarticGuardTable

end

section

set_option autoImplicit false
set_option maxHeartbeats 1920000

noncomputable section

namespace RSGPaper.QuarticCanonicalWitness

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette

open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

def NonemptyClauses (clauses : List (Clause side)) : Prop :=
  ∀ c ∈ clauses, ∃ j slot sign, c j = some (slot,sign)

end RSGPaper.QuarticCanonicalWitness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticChartCentral

open ChartTransporters
open scoped commutatorElement

variable {V : Type} (ch : BinaryChart V)

/-- The profile is annihilated by every iterated difference of the indicated length. -/
def Vanishes : ℕ → Profile ch.d ch.r → Prop
  | 0,f => f = 0
  | n+1,f => ∀ a, Vanishes n (delta a f)

end RSGPaper.QuarticChartCentral

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticClauseOffset

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticAuxJoint
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticAssignmentRead
open QuarticFixedRows
open QuarticProjectedData

variable {side : ℕ}

def offset (p : QuarticSliceRead.Potential side) (u : Data side) : Data side :=
  QuarticJointGuards.delta u (gradient p) (read side (b u))

end RSGPaper.QuarticClauseOffset

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.QuarticOccurrences

open RSGRecognition

abbrev Occurrence (φ : Formula) := Fin φ.length × Fin 3

def literal {φ : Formula} (p : Occurrence φ) : Literal := φ.get p.1 p.2

def address {φ : Formula} (p : Occurrence φ) : ℕ := 3 * p.1.val + p.2.val

theorem address_injective (φ : Formula) : Function.Injective (@address φ) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ equal
  change 3*i.val + a.val = 3*j.val + b.val at equal
  have left : i.val = j.val := by omega
  have right : a.val = b.val := by omega
  exact Prod.ext (Fin.ext left) (Fin.ext right)

def Linked {φ : Formula} (p q : Occurrence φ) : Prop :=
  address p < address q ∧ (literal p).1 = (literal q).1 ∧
    ∀ r : Occurrence φ, address p < address r → address r < address q → (literal r).1 ≠ (literal p).1

theorem unique_successor {φ : Formula} {p q r : Occurrence φ}
    (hq : Linked p q) (hr : Linked p r) : q = r := by
  rcases lt_trichotomy (address q) (address r) with less | equal | greater
  · exact (hr.2.2 q hq.1 less hq.2.1.symm).elim
  · exact address_injective φ equal
  · exact (hq.2.2 r hr.1 greater hr.2.1.symm).elim

theorem unique_predecessor {φ : Formula} {p q r : Occurrence φ}
    (hp : Linked p r) (hq : Linked q r) : p = q := by
  rcases lt_trichotomy (address p) (address q) with less | equal | greater
  · exact (hp.2.2 q less hq.1 (hq.2.1.trans hp.2.1.symm)).elim
  · exact address_injective φ equal
  · exact (hq.2.2 p greater hp.1 (hp.2.1.trans hq.2.1.symm)).elim

def conflict (φ : Formula) : SimpleGraph (Occurrence φ) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ Linked p q ∨ Linked q p)
  symm := ⟨by
    intro p q edge
    rcases edge with ⟨ne,same | forward | backward⟩
    · exact ⟨ne.symm,Or.inl same.symm⟩
    · exact ⟨ne.symm,Or.inr (Or.inr forward)⟩
    · exact ⟨ne.symm,Or.inr (Or.inl backward)⟩⟩
  loopless := ⟨fun _ edge => edge.1 rfl⟩

noncomputable def neighbors (φ : Formula) (p : Occurrence φ) : Finset (Occurrence φ) := by
  classical
  exact Finset.univ.filter ((conflict φ).Adj p)

theorem degree_bound (φ : Formula) (p : Occurrence φ) :
    (neighbors φ p).card ≤ 4 := by
  classical
  let clause := (Finset.univ.erase p.2).map
    (⟨fun i : Fin 3 => (p.1,i),fun _ _ h => congrArg Prod.snd h⟩ : Fin 3 ↪ Occurrence φ)
  let after := Finset.univ.filter (Linked p)
  let before := Finset.univ.filter (fun q => Linked q p)
  have clauseSize : clause.card = 2 := by
    simp [clause]
  have afterSize : after.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro q r hq hr
    exact unique_successor (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hr).2
  have beforeSize : before.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro q r hq hr
    exact unique_predecessor (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hr).2
  have sub : neighbors φ p ⊆ (clause ∪ after) ∪ before := by
    intro q h
    have edge : (conflict φ).Adj p q := (Finset.mem_filter.mp h).2
    rcases edge with ⟨ne,same | forward | backward⟩
    · apply Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      apply Finset.mem_map.mpr
      have neq : q.2 ≠ p.2 := fun equal => ne (Prod.ext same equal.symm)
      exact ⟨q.2,Finset.mem_erase.mpr ⟨neq,Finset.mem_univ _⟩,Prod.ext same rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,forward⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,backward⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have unionBound := Finset.card_union_le clause after
  omega

end RSGPaper.QuarticOccurrences

end

section

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace RSGPaper.QuarticColoring

open RSGRecognition
open QuarticOccurrences

theorem greedy {V : Type} [Fintype V] (G : SimpleGraph V) (near : V → Finset V)
    (correct : ∀ u v, v ∈ near u ↔ G.Adj u v) {q : ℕ} (positive : 0 < q)
    (degree : ∀ u, (near u).card < q) : G.Colorable q := by
  classical
  have colorOn (A : Finset V) : ∃ f : V → Fin q,
      ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → f u ≠ f v := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,positive⟩, by simp⟩
    | @insert x A fresh ih =>
      obtain ⟨f,proper⟩ := ih
      let used := (near x ∩ A).image f
      have size : used.card < (Finset.univ : Finset (Fin q)).card := by
        rw [Finset.card_univ,Fintype.card_fin]
        exact (Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_left)).trans_lt (degree x)
      obtain ⟨new,_,unused⟩ := Finset.exists_mem_notMem_of_card_lt_card size
      have different (v : V) (vA : v ∈ A) (edge : G.Adj x v) : new ≠ f v :=
        fun eq => unused (Finset.mem_image.mpr ⟨v,Finset.mem_inter.mpr ⟨(correct x v).mpr edge,vA⟩,eq.symm⟩)
      have noX (y : V) (hy : y ∈ A) : y ≠ x := by
        intro eq
        subst y
        exact fresh hy
      refine ⟨Function.update f x new,?_⟩
      intro u uA v vA edge
      rcases Finset.mem_insert.mp uA with rfl | iu
      · rcases Finset.mem_insert.mp vA with rfl | iv
        · exact (G.ne_of_adj edge rfl).elim
        · rw [Function.update_self,Function.update_of_ne (noX v iv)]
          exact different v iv edge
      · rcases Finset.mem_insert.mp vA with rfl | iv
        · rw [Function.update_self,Function.update_of_ne (noX u iu)]
          exact (different u iu (G.adj_symm edge)).symm
        · rw [Function.update_of_ne (noX u iu),Function.update_of_ne (noX v iv)]
          exact proper u iu v iv edge
  obtain ⟨f,proper⟩ := colorOn Finset.univ
  exact ⟨SimpleGraph.Coloring.mk f fun {u v} edge => proper u (Finset.mem_univ _) v (Finset.mem_univ _) edge⟩

theorem colored (φ : Formula) : (conflict φ).Colorable 5 := by
  apply greedy (conflict φ) (neighbors φ)
  · intro u v
    simp [neighbors]
  · decide
  · intro u
    have bound := degree_bound φ u
    omega

end RSGPaper.QuarticColoring

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticDataSpan

open BooleanMonomials
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor

variable {side : ℕ}

def derivatives (p : Potential side) : Submodule Bit (Data side) :=
  Submodule.span Bit {z | ∃ a b c, z = tensor p a b c}

end RSGPaper.QuarticDataSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1540000

noncomputable section

namespace RSGPaper.QuarticNativeWitnessSpace

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGraphSteps (Channel Factor Vertex primary)
open QuarticRootAction
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def constant (side : ℕ) : Label side →ₗ[Bit] (Position side → Label side) where
  toFun z := fun _ => z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constants (S : Submodule Bit (Position side → Label side)) : Submodule Bit (Label side) :=
  S.comap (constant side)

end RSGPaper.QuarticNativeWitnessSpace

end

section

set_option autoImplicit false
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticNormalizationData

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticSecondCorrection
open QuarticDataTensor

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def Shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) : Prop :=
  ∀ x, f x = (QuarticCanonicalData.profile p x,firstProfile side x,QuarticNativeSecond.profile (dataWidth side) x+L x)

def DifferenceClosed (S : Submodule Bit (Position side → Label side)) : Prop :=
  ∀ f ∈ S, ∀ a : Position side, Δ a f ∈ S

end RSGPaper.QuarticNormalizationData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1760000

noncomputable section

namespace RSGPaper.QuarticGuardLaws

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps (Channel Vertex primary marker width primaryGeometry)
open QuarticRootAction (Profiles)
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def Holds (clauses : List (Clause side)) (j : Channel) (copy : Bool) (f : Position side → Label side) : Prop :=
  ∀ a ≠ 0, ∀ r : NativeRow side, Request clauses j copy a r → ∀ x, r.1 (Δ a f x) = r.2

end RSGPaper.QuarticGuardLaws

end

section

set_option autoImplicit false
set_option maxHeartbeats 1820000

noncomputable section

namespace RSGPaper.QuarticNormalizeGuards

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardLaws
open QuarticProjectedData
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def second (f : Position side → Label side) : Position side → Position side := fun x => (f x).2.2

end RSGPaper.QuarticNormalizeGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondSupport

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNativeSecond
open QuarticGuardTable
open QuarticGuardLaws
open QuarticNormalizeGuards
open QuarticGraphSteps (Channel)

variable {side : ℕ}

def finalBlock (side : ℕ) : QuarticSecondPolar.Gradient (E (dataWidth side)) →ₗ[Bit] E (dataWidth side) :=
  (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

def allowed (side : ℕ) : Submodule Bit (Position side) :=
  (finalBlock side).ker.map (embedding (dataWidth side))

end RSGPaper.QuarticSecondSupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticLocalStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticFirstPolar
open QuarticGuardRows
open QuarticCanonicalProfiles

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

structure Residual (h : Position side → Label side) : Prop where
  quadratic : ∀ a x, (Δ a h x).2 = 0
  constantData : ∀ a x, (Δ a h x).1 = (Δ a h 0).1
  orthogonal : ∀ a x, dot (QuarticProjectedData.read side a) (Δ a h x).1 = 0

def expression (w : Slot side → Bit) (ε : Bit) (b : Position side) (h : Position side → Label side) :
    Position side → Label side := ε•native w + Δ b (native w) + h

end RSGPaper.QuarticLocalStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNormalizedModel

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizeGuards
open QuarticGuardTable
open QuarticGuardLaws
open QuarticDataTensor
open QuarticNormalizationData
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

structure Model (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (f : Profile (posWidth side) (labWidth side)) where
  center : Position side
  potential : Coefficients (dataWidth side)
  correction : Position side →ₗ[Bit] Position side
  keeps : Holds clauses channel copy (QuarticNormalizeProfile.centered (decode f) center)
  shape : Shape (QuarticNormalizeProfile.centered (decode f) center) potential correction
  rows : QuarticFixedRows.Constrained potential
  grouped : ∀ T, potential T ≠ 0 → Set.InjOn (group side) (T : Set (Fin (dataWidth side)))
  degree : HomogeneousBound potential
  output_support : ∀ x, (QuarticNormalizeProfile.centered (decode f) center x).2.2 ∈
    QuarticSecondSupport.allowed side

variable {clauses : List (Clause side)} {channel : Channel} {copy : Bool}
  {f : Profile (posWidth side) (labWidth side)}

end RSGPaper.QuarticNormalizedModel

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction

open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

abbrev VertexAt (side : ℕ) := Vertex (fun _ => posWidth side) (fun _ => labWidth side)

def Satisfies (clauses : List (Clause side)) (w : Channel → Slot side → Bit) : Prop :=
  ∀ c ∈ clauses, ∃ j slot sign, c j = some (slot,sign) ∧ w j slot+(if sign then 1 else 0) = 1

end RSGPaper.QuarticSufficiency

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticUncoloredChart

open BooleanMonomials
open QuarticChannelLayout
open ChartTransporters
open ColorRemovalGraph
open ColorRemovalGroup

variable {U : Type} {t : ℕ}

def boolBit : Bool ≃ Bit where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

def sideWord : Bool ≃ Pos 1 := boolBit.trans oneCube.symm.toEquiv

def extended (C : BinaryChart U) (t : ℕ) : BinaryChart (Vertex U t) where
  d := C.d+1
  r := C.r+t
  coord := {
    toFun v := ((splitCube C.d 1).symm ((C.coord v.1).1,sideWord v.2.1),
      (splitCube C.r t).symm ((C.coord v.1).2,v.2.2))
    invFun p := let a := splitCube C.d 1 p.1
      let b := splitCube C.r t p.2
      (C.coord.symm (a.1,b.1),sideWord.symm a.2,b.2)
    left_inv := by
      rintro ⟨u,s,v⟩
      simp only [LinearEquiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.eta]
    right_inv := by
      rintro ⟨p,q⟩
      simp only [Equiv.apply_symm_apply,Prod.eta,LinearEquiv.symm_apply_apply]
  }

end RSGPaper.QuarticUncoloredChart

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticGraphSize

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticChannelLayout

def coloredExponent (side : ℕ) : ℕ := 518*dataWidth side+802

end RSGPaper.QuarticGraphSize

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticGraphReduction

open RSGRecognition
open QuarticGuardTable
open QuarticSufficiency
open QuarticCanonicalWitness
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

def basePalette (clauses : List (Clause side)) :=
  QuarticPalette.palette (QuarticGuardTable.rules clauses)

def baseChart (side : ℕ) : BinaryChart (VertexAt side) :=
  QuarticColoredChart.chart (fun _ => posWidth side) (fun _ => labWidth side)

abbrev colorCount (clauses : List (Clause side)) :=
  Fintype.card ↥(QuarticPalette.colors (QuarticGuardTable.rules clauses))

abbrev labelDimension (side : ℕ) := 16*coloredExponent side

end RSGPaper.QuarticGraphReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATWidth

open RSGRecognition
open QuarticOccurrences
open QuarticChannelLayout

 theorem side_exists (φ : Formula) : ∃ d : ℕ, 3 ≤ d ∧ 3*φ.length ≤ d^4 := by
  let d := 3*φ.length+3
  have positive : 0 < d := by omega
  refine ⟨d,by omega,?_⟩
  calc
    3*φ.length ≤ d := by omega
    _ = d^1 := (pow_one d).symm
    _ ≤ d^4 := Nat.pow_le_pow_right positive (by decide)

def side (φ : Formula) : ℕ := Nat.find (side_exists φ)

theorem enough (φ : Formula) : 3 ≤ side φ ∧ 3*φ.length ≤ (side φ)^4 :=
  Nat.find_spec (side_exists φ)

theorem occurrence_bound {φ : Formula} (p : Occurrence φ) : address p < 3*φ.length := by
  have first := p.1.isLt
  have second := p.2.isLt
  unfold address
  omega

def slots (φ : Formula) : Occurrence φ ↪ Slot (side φ) :=
  let rank (p : Occurrence φ) : Fin ((side φ)^4) := ⟨address p,(occurrence_bound p).trans_le (enough φ).2⟩
  let E := Fintype.equivFinOfCardEq (slot_card (side φ))
  ⟨fun p => E.symm (rank p),fun p q equal => address_injective φ (congrArg Fin.val (E.symm.injective equal))⟩

end RSGPaper.QuarticSATWidth

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticSATClauses

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)

variable {φ : Formula}

abbrev ExpandedLiteral (φ : Formula) := Occurrence φ × Bool
abbrev ExpandedClause (φ : Formula) := List (ExpandedLiteral φ)

def original (φ : Formula) (i : Fin φ.length) : ExpandedClause φ :=
  List.ofFn fun j : Fin 3 => ((i,j),!(literal (i,j)).2)

def linkList (φ : Formula) : List (Occurrence φ × Occurrence φ) := by
  classical
  exact ((Finset.univ : Finset (Occurrence φ × Occurrence φ)).filter fun p => Linked p.1 p.2).toList

def equalize (p q : Occurrence φ) : List (ExpandedClause φ) :=
  [[(p,true),(q,false)],[(p,false),(q,true)]]

def allClauses (φ : Formula) : List (ExpandedClause φ) :=
  (List.ofFn (original φ)) ++ (linkList φ).flatMap (fun p => equalize p.1 p.2)

def color (φ : Formula) : Occurrence φ → Channel :=
  fun p => Fin.castLE (by decide : 5 ≤ 7) ((Classical.choice (QuarticColoring.colored φ)) p)

end RSGPaper.QuarticSATClauses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATEncoding

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticSATClauses
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)
open QuarticGuardTable (Clause)
open QuarticCanonicalWitness (NonemptyClauses)
open QuarticSufficiency (Satisfies)
open QuarticUncoloredChart (boolBit)

variable {φ : Formula}

def lookup (φ : Formula) (channel : Channel) : ExpandedClause φ → Option (Slot (side φ) × Bool)
  | [] => none
  | x::ys => if color φ x.1 = channel then some (slots φ x.1,x.2) else lookup φ channel ys

def guardClause (φ : Formula) (c : ExpandedClause φ) : Clause (side φ) :=
  fun channel => lookup φ channel c

def clauses (φ : Formula) : List (Clause (side φ)) := (allClauses φ).map (guardClause φ)

end RSGPaper.QuarticSATEncoding

end


