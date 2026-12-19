-- Prove2me | Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
-- name    : GramFrameFiniteModel
-- status  : Definition
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:48:59.575371+00:00
-- url     : https://prove2.me/theorems/524d4ff5-f202-5ffa-b8a6-8763a1183be7
-- title:
--   Finite laws, moments and energy
-- statement:
--   A finite law has real atoms $x_s$ and nonnegative weights $p_s$ of sum one. The definitions specify the ordered tensor $M=\sum_s p_s x_s^{\otimes n}$, the direction test $\sum_s p_s\langle x_s,v\rangle^n$, the energy of an independent pair and the squared distance of two moment tensors. At order $2k$, the certificate fixes a pointwise polynomial equal to $L r(v)^k$ and support on $r=1$. The optimality predicate includes attainment, comparison with every feasible finite law, equality and the two deficit statements. The reference condition requires exact representation of the Euclidean power for every real vector.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Sections 1–2, pp. 1–2

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
noncomputable section
namespace Gram
open Finset
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
def dot (x y : I → ℝ) : ℝ := ∑ i, x i * y i
def form (n : ℕ) (p : S → ℝ) (X : S → I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ s, p s * dot (X s) x ^ n
def feature {n : ℕ} (x : I → ℝ) (f : Fin n → I) := ∏ j, x (f j)
def moment (n : ℕ) (p : S → ℝ) (X : S → I → ℝ) (f : Fin n → I) :=
  ∑ s, p s * feature (X s) f
def energy (n : ℕ) (p : S → ℝ) (X : S → I → ℝ) :=
  ∑ s, p s * form n p X (X s)
end Gram
end
noncomputable section
namespace Gram
variable {I : Type} [DecidableEq I]
variable [Fintype I]
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I : Type} [Fintype I] (a : I → ℝ)
variable [DecidableEq I]
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
def gap (n : ℕ) (p : S → ℝ) (X : S → I → ℝ) (q : T → ℝ) (Y : T → I → ℝ) :=
  ∑ f, (moment n p X f - moment n q Y f)^2
structure Certificate (k : ℕ) (q : T → ℝ) (Y : T → I → ℝ) (r : (I → ℝ) → ℝ)
    (L : ℝ) : Prop where
  mass : ∑ t, q t = 1
  weights : ∀ t, 0 ≤ q t
  level : ∀ t, r (Y t) = 1
  polynomial : ∀ x, form (2*k) q Y x = L * r x ^ k
  positive : 0 < L
  radius : ∀ x, 0 ≤ r x
variable {k : ℕ} {q : T → ℝ} {Y : T → I → ℝ} {r : (I → ℝ) → ℝ} {L : ℝ}
  (c : Certificate k q Y r L)
include c
variable (hk : 1 ≤ k) (p : S → ℝ) (X : S → I → ℝ) (hp : ∑ s, p s = 1)
    (hw : ∀ s, 0 ≤ p s) (hr : ∑ s, p s * r (X s) = 1)
include hk hp hw hr
end Gram
end
noncomputable section
namespace Gram.Compress
open Finset
variable {S J : Type}
end Gram.Compress
end
noncomputable section
namespace Gram.Cub
open Finset
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
end Gram.Cub
end
noncomputable section
namespace Gram
namespace Cub
open Finset
variable {I S : Type} [Fintype I] [Fintype S]
end Cub
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I S : Type} [Fintype I] [Fintype S]
structure Ref (k : ℕ) (w : S → ℝ) (Z : S → I → ℝ) : Prop where
  weights : ∀ s, 0 ≤ w s
  poly : ∀ x, form (2*k) w Z x = (∑ i, x i ^ 2)^k
def rad (b x : I → ℝ) := ∑ i, b i * x i ^ 2
def quad (b z : I → ℝ) := ∑ i, b i ^ 2 * z i ^ 2
def obj (k : ℕ) (w : S → ℝ) (Z : S → I → ℝ) (b : I → ℝ) :=
  ∑ s, w s * quad b (Z s) ^ k
variable {k : ℕ} {w : S → ℝ} {Z : S → I → ℝ} (R : Ref k w Z)
include R
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {w : S → ℝ} {Z : S → I → ℝ}
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I S : Type} [Fintype I] [Fintype S]
variable {k : ℕ} {w : S → ℝ} {Z : S → I → ℝ} {b l : I → ℝ}
end Gram
end
noncomputable section
namespace Gram
open Finset Filter Topology
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I S : Type} [Fintype I] [Fintype S]
variable {k : ℕ} {w : S → ℝ} {Z : S → I → ℝ} {l : I → ℝ}
variable [DecidableEq I]
end Gram
end
noncomputable section
namespace Gram
open Finset
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
  {k : ℕ} {w : S → ℝ} {Z : S → I → ℝ} {l : I → ℝ}
end Gram
end
noncomputable section
namespace Gram
namespace Squeeze
open Finset
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    {p : S → ℝ} {Y : S → I → ℝ} {q : T → ℝ} {X : T → I → ℝ} {b : I → ℝ}
end Squeeze
open Squeeze
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
def Fits (l : I → ℝ) (p : S → ℝ) (X : S → I → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧ ∀ x, form 2 p X x = rad l x
variable {l b : I → ℝ} {p : S → ℝ} {X : S → I → ℝ}
def Optimal (k : ℕ) (l b : I → ℝ) (L : ℝ) (q : T → ℝ) (Y : T → I → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ dot l b = 1 ∧ Certificate k q Y (rad b) L ∧
  Fits l q Y ∧ energy (2*k) q Y = L ∧
  ∀ (A : Type) [Fintype A] (p : A → ℝ) (X : A → I → ℝ), Fits l p X →
    L ≤ energy (2*k) p X ∧
    (energy (2*k) p X = L ↔ moment (2*k) p X = moment (2*k) q Y) ∧
    (energy (2*k) p X - L = gap (2*k) p X q Y +
      2 * L * ∑ s, p s * (rad b (X s)^k - 1 - k * (rad b (X s)-1))) ∧
    gap (2*k) p X q Y + 2*L*((k:ℝ)-1) * (∑ s, p s * (rad b (X s)-1)^2)
      ≤ energy (2*k) p X - L
end Gram
end
namespace Gram
variable {I : Type} [Fintype I] [DecidableEq I]
end Gram
noncomputable section
namespace Gram
end Gram
end
namespace Gram
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
  {l b : I → ℝ} {p : S → ℝ} {X : S → I → ℝ} {k : ℕ} {L : ℝ}
end Gram
noncomputable section
namespace Gram
open Finset Filter Topology
variable {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {l b : I → ℝ}
    {p : S → ℝ} {X : S → I → ℝ} {L : ℝ}
end Gram
end
noncomputable section
namespace Gram
open Finset
variable {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {l b : I → ℝ}
    {p : S → ℝ} {X : S → I → ℝ} {L : ℝ}
end Gram
end


