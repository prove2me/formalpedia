-- Prove2me | Definitions.hex_ab.hex_0d.Def_QW02_coverable
-- name    : QW02_coverable
-- status  : Definition
-- author  : @mprotti
-- created : 2026-12-19T15:45:42.941385+00:00
-- url     : https://prove2.me/theorems/ab0d08ad-6416-5514-a358-95a3d308a3a9
-- title:
--   Flagged path channels and exact recovery by a common encoder
-- statement:
--   For prime $p$ and path length $L\ge2$, let $F=\mathbb Z/p\mathbb Z$, $H=\{A,0,\ldots,L\}$ and $b=(d,u)\in F\times F^{L+1}$. The input label is $(b,t)$ and the receiver label is $(y,t)$. Branch $b$ of the anchor reads input $(b,t)$ into $(d,t)$. At vertex $i$, it reads $((d,u+t e_i),t)$ into $(c_i,t)$ with factor $\exp(-2\pi\mathrm i\,t\theta_i(u)/p)$. Here $\theta_L=u_{L-1}$ and other exponents vanish. The flags are $c_0=\sum_{j=2}^L u_j$, $c_i=u_{i-1}+u_{i+1}$ for $0<i<L$ and $c_L=d$. The branches are Kraus matrices. A set $S\subseteq H$ is coverable if one finite trace-preserving Kraus encoder admits, for each $h\in S$, a trace-preserving joint decoder such that the composite channel acts identically on every complex $p\times p$ matrix.
-- source:
--   Common quantum encoders for n histories. Private AI-assisted research note prepared for Matthew Protti, 17 December 2026, Theorem 2, page 3 and the recovery definition on page 1.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Sqrt

namespace QW02
namespace PathObstruction

abbrev Config (L : ℕ) (R : Type*) := Fin (L + 1) → R

variable {L : ℕ} {R : Type*} [CommRing R]

/-- The local information available at each site. -/
def row (u : Config L R) (i : Fin (L + 1)) : R :=
  if i.val = 0 then ∑ j : Fin (L + 1) with 2 ≤ j.val, u j
  else if h : i.val < L then
    u ⟨i.val - 1, by omega⟩ + u ⟨i.val + 1, by omega⟩
  else 0

/-- Extra phase exponent supported only at the right endpoint. -/
def drift (u : Config L R) (i : Fin (L + 1)) : R :=
  if i.val = L then u ⟨L - 1, by omega⟩ else 0

variable {p : ℕ} [Fact p.Prime]
/-- The standard phase, with the same sign convention as QW01.root. -/
noncomputable def phase (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

end PathObstruction

namespace PathBranches
open PathObstruction
open scoped Matrix
noncomputable section

section Kraus

variable {J F I : Type} [Fintype J] [Fintype F] [DecidableEq F] [Fintype I]

def TP (A : J → Matrix I F ℂ) : Prop := ∑ j, (A j)ᴴ * A j = 1

def Recovers (A : J → Matrix F F ℂ) : Prop :=
  ∀ X : Matrix F F ℂ, (∑ j, A j * X * (A j)ᴴ) = X

end Kraus

abbrev Site (p : ℕ) := ZMod p
abbrev History (L : ℕ) := Option (Fin (L + 1))
abbrev Env (L p : ℕ) := Site p × Config L (Site p)
abbrev Input (L p : ℕ) := Env L p × Site p
abbrev Block (p : ℕ) := Matrix (Site p) (Site p) ℂ
abbrev Encoding (L p : ℕ) := Matrix (Input L p) (Site p) ℂ

variable {L p : ℕ} [Fact p.Prime]

/-- Translate coordinate i by t. -/
def translate (u : Config L (Site p)) (i : Fin (L + 1)) (t : Site p) : Config L (Site p) :=
  fun j => u j + if j.val = i.val then t else 0
/-- Both the anchor and the right endpoint see the spectator flag. -/
def flag (h : History L) (b : Env L p) : Site p :=
  match h with
  | none => b.1
  | some i => if i.val = L then b.1 else row b.2 i

end
end PathBranches

namespace PathJoint
open PathObstruction PathBranches
open scoped Matrix
noncomputable section

abbrev Receiver (p : ℕ) := Site p × Site p

variable {L p : ℕ} [Fact p.Prime]

def put (y : Site p) : Matrix (Receiver p) (Site p) ℂ :=
  Matrix.of fun w t => if w = (y,t) then 1 else 0

def selected (h : History L) (w : Input L p) : Input L p :=
  match h with
  | none => w
  | some i => ((w.1.1, translate w.1.2 i w.2), w.2)

def factor (h : History L) (w : Input L p) : ℂ :=
  match h with
  | none => 1
  | some i => phase (-(w.2 * drift w.1.2 i))

def extract (h : History L) (b : Env L p) : Matrix (Site p) (Input L p) ℂ :=
  Matrix.of fun t v => if selected h (b,t) = v then factor h (b,t) else 0

def channel (h : History L) (b : Env L p) : Matrix (Receiver p) (Input L p) ℂ :=
  put (flag h b) * extract h b

def JointExact {m : ℕ} (E : Fin m → Encoding L p) (h : History L) : Prop :=
  ∃ (n : ℕ) (D : Fin n → Matrix (Site p) (Receiver p) ℂ), TP D ∧
    Recovers (fun z : Fin m × Env L p × Fin n =>
      D z.2.2 * channel h z.2.1 * E z.1)

end
end PathJoint

open PathBranches PathJoint

def coverable {L : ℕ} (p : ℕ) [Fact p.Prime] (S : Set (History L)) : Prop :=
  ∃ (m : ℕ) (E : Fin m → Encoding L p), TP E ∧ ∀ h ∈ S, JointExact E h

end QW02


