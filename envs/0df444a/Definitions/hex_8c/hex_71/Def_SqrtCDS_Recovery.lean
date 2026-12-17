-- Prove2me | Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery
-- name    : SqrtCDS_Recovery
-- status  : Definition
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:19:34.149662+00:00
-- url     : https://prove2.me/theorems/8c7192d0-6690-582a-bf87-94bb877d6349
-- title:
--   Local recovery, matrix approximation and entropy deficit
-- statement:
--   The recovery score measures how well a decoder recovers half of a Bell pair after local encoding. The definitions relate its correlation with the inner product sign to entropy deficit and approximation by sums of tensor products. They specify the intermediate bounds used to prove the disclosure and routing results.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Quantum/Interfaces.lean#L9-L10

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

-- Quantum/Interfaces.lean

section

namespace QuantumCDS

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Joint amplitudes on reference qubit, Alice's registers and Bob's registers. -/
abbrev Wave (X Y : Type) := Q → X → Y → ℂ

/-- Bell-test probability after Bob decodes. -/
def score (v : Wave X Y) (d : Decoder Y) : ℝ :=
  (∑ x, ∑ j : d.Env, ‖∑ s, ∑ y, d.op.amp (s,j) y * v s x y‖ ^ 2) / 2

def bias {n : ℕ} (f : Word n → Word n → ℝ) : ℝ :=
  mean fun x y => if ip x y then -f x y else f x y

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

/-- Alice outputs the reference, X and U. Bob outputs Y and V.
In disclosure X and Y are discarded. In routing Alice keeps X, sends U,
and Bob sends Y and keeps V. -/
structure Encoders (n : ℕ) (L R X Y U V : Type)
    [Fintype L] [Fintype R] [Fintype X] [Fintype Y] [Fintype U] [Fintype V] where
  a : Word n → Iso L (Q × X × U)
  b : Word n → Iso R (Y × V)

def encode (v : Pure L R) (a : Iso L (Q × X × U)) (b : Iso R (Y × V)) :
    Wave (X × Y) (U × V) :=
  fun s x u => ∑ l, a.amp (s,x.1,u.1) l * ∑ r, b.amp (x.2,u.2) r * v.amp l r

def Encoders.wave (e : Encoders n L R X Y U V) (v : Pure L R) (x y : Word n) :
    Wave (X × Y) (U × V) := encode v (e.a x) (e.b y)

def recover (w : Source L R) (e : Encoders n L R X Y U V)
    (x y : Word n) (d : Decoder (U × V)) : ℝ :=
  ∑ i, w.p i * score (e.wave (w.state i) x y) d

def optimal (w : Source L R) (e : Encoders n L R X Y U V) (x y : Word n) : ℝ :=
  sSup (Set.range (recover w e x y))

/-- A nonzero Walsh coefficient of the *optimal* Bell score is the
common analytic target. The two resource lower bounds are separate. -/
def LocalBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R]
      (w : Source L R) (e : Encoders n L R X Y U V),
      g ≤ |bias (optimal w e)| →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

variable {Z : Type} [Fintype Z]

/-- The probability of a binary outcome is the squared norm after
applying a contraction. -/
structure Effect (Z Y : Type) [Fintype Z] [Fintype Y] where
  K : Type
  [finiteK : Fintype K]
  amp : K → Z → Y → ℂ
  contraction : ∀ v : Z → Y → ℂ,
    (∑ k, ‖∑ z, ∑ y, amp k z y * v z y‖ ^ 2) ≤ ∑ z, ∑ y, ‖v z y‖ ^ 2

attribute [instance] Effect.finiteK

end
end QuantumCDS
end


-- Quantum/Operator.lean

section

namespace QuantumCDS

open scoped ComplexOrder

noncomputable section

variable {n : ℕ} {I A B : Type}

variable [Fintype I] [DecidableEq I]

def deficit (M : Matrix I I ℂ) : ℝ := Real.logb 2 (Fintype.card I) - entropy M

def density (M : Matrix I I ℂ) : Prop := M.PosSemidef ∧ M.trace = 1

def boundedSpectrum (M : Matrix I I ℂ) (b : ℝ) : Prop :=
  ((↑((2:ℝ)^b) : ℂ) • (1 : Matrix I I ℂ) - (Fintype.card I : ℂ) • M).PosSemidef

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def ApproxRank (M : Table n A B) (c b : ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 2 →
    ∃ (M' : Table n A B) (r : ℕ), HasRank M' r ∧
      Real.logb 2 (1 + (r : ℝ)) ≤ c * (b + Real.logb 2 (1/ξ)) ∧
      ∀ x y, nuclear (M x y - M' x y) ≤ ξ

def Prepared (M : Table n A B) (c b : ℝ) : Prop :=
  (∀ x y, density (M x y) ∧ boundedSpectrum (M x y) (c*b)) ∧ ApproxRank M c b

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V]

def response (M : Matrix ((Q × U) × V) ((Q × U) × V) ℂ) (d : Decoder (U × V)) : ℝ :=
  (∑ j : d.Env, ∑ s : Q, ∑ u : U × V, ∑ t : Q, ∑ v : U × V,
    d.op.amp (s,j) u * M ((s,u.1),u.2) ((t,v.1),v.2) * star (d.op.amp (t,j) v)).re / 2

def best (M : Matrix ((Q × U) × V) ((Q × U) × V) ℂ) : ℝ :=
  sSup (Set.range (response M))

end
end QuantumCDS
end


-- Quantum/Analytic.lean

section

namespace QuantumCDS

noncomputable section

open Real Finset Filter

def Scale (n : ℕ) (b : ℝ) : Prop := 1 ≤ b ∧ Real.logb 2 ((n:ℝ)+2) ≤ b

/-- A test is a finite family of entropy deficits with a bound on the
sum of the absolute coefficients, uniform over the output sizes. -/
def Entropic (n : ℕ) (f : Word n → Word n → ℝ) (c b : ℝ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (M : Table n A B), Prepared M c b ∧ f = fun x y => deficit (M x y)

def DecoderApproximation : Prop :=
  ∀ η c : ℝ, 0 < η → η < 1 / 10 → 1 ≤ c →
    ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧
    ∀ n : ℕ, ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n (Q × A) B), Prepared M c b →
    ∃ (m : ℕ) (a : Fin m → ℝ) (f : Fin m → Word n → Word n → ℝ),
      (∑ i, |a i|) ≤ K ∧ (∀ i, Entropic n (f i) C b) ∧
      ∀ x y, |best (M x y) - ∑ i, a i * f i x y| ≤ η

def RecoveryBound : Prop :=
  ∀ h c : ℝ, 0 < h → 1 ≤ c → ∃ d : ℝ, 0 < d ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n (Q × A) B), Prepared M c b →
      h ≤ |bias (fun x y => best (M x y))| → d * Real.sqrt n ≤ b

end
end QuantumCDS
end


-- Quantum/ChoiPolynomial.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Letter := Q × Q

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiWords.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

variable {K : Type} [Fintype K] [DecidableEq K]

structure Terms where
  I : Type
  [finite : Fintype I]
  a : I → ℝ
  w : I → List Letter

attribute [instance] Terms.finite

end
end Choi
end QuantumCDS
end


-- Quantum/Representation.lean

section

namespace QuantumCDS

noncomputable section

open Real Finset

/-- Two complex linear maps on the reference qubit, in matrix units. -/
structure QubitPair where
  J : Type
  [finite : Fintype J]
  [decEq : DecidableEq J]
  coeff : Bool → J → J → Q → Q → ℂ

attribute [instance] QubitPair.finite QubitPair.decEq

end
end QuantumCDS
end


-- Quantum/Uniform.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]

structure Input where
  A : Type
  B : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [da : DecidableEq A]
  [db : DecidableEq B]
  Z : Matrix ((Q × A) × B) ((Q × A) × B) ℂ
  hd : density Z

attribute [instance] Input.fa Input.fb Input.da Input.db

end
end Uniform
end QuantumCDS
end


