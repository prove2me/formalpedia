-- Prove2me | Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
-- name    : RennesonMinModulusDefs02
-- status  : Definition
-- author  : @jarfo
-- created : 2026-12-14T18:19:27.074622+00:00
-- url     : https://prove2.me/theorems/f8029be8-03f5-57e3-ae2e-8005c1b4be3b
-- title:
--   Definitions for Renneson's minimum-modulus proof, part 2
-- statement:
--   Second part of the definitions used by the Prove2Me port of R. Renneson's Lean proof of the minimum-modulus theorem (hexagon:2612.01482v1). It imports part 1. It contains:
--   - the exchange profile of a board, with row masses, weights and balanced and residual rows (Sections 6 and 7);
--   - local cells, faces and sites of the signed-row counts (Section 4);
--   - deletion, pricing and even-cycle notions of the reduction and the small cases (Sections 2 and 3);
--   - the two-center masks and parities (Section 6);
--   - the explicit systems of Section 9: `FormalLayers.matrix n`, the predicate `Profile n x` (every coordinate of $x$ lies in $[0,1]$ and every row holds), the length-layer data and the compressed certificate tapes with their checker `pass`;
--   - the layout notions linking a board to these systems (`FormalSteps.Layout`).
--
--   The definitions are copied verbatim from the source, commit e6ccf3c, apart from the namespace wrapper.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_fb.hex_f7.Def_RennesonMinModulusDefs01

namespace Renneson

section -- FormalLayers.ExchangeProfile
namespace FormalLayers
open Finset
noncomputable section

def higherRanks (n : ℕ) (m j : ℤ) : Finset (ℕ × ℕ) :=
  ((ranks n).filter (fun z => decide (massAllowed m j z.1 z.2))).toFinset

/-- p_{m,j} and the two commonly used unmatched / single-match fractions. -/
def frac (x : Var → ℝ) (m j : ℤ) := x (.p m j)
def unmatched (x : Var → ℝ) (j : ℤ) := frac x (-1) j
def singleMatch (x : Var → ℝ) (j : ℤ) := frac x 1 j

/-- Summation within one pair class, with its mass normalization retained. -/
def weightedMass (n : ℕ) (x : Var → ℝ) (m j : ℤ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ z ∈ higherRanks n m j, f z.1 z.2 * x (.mass m j z.1 z.2)

def higherMass (n : ℕ) (x : Var → ℝ) (m j : ℤ) :=
  weightedMass n x m j (fun _ _ => 1)

def properPart (n : ℕ) (x : Var → ℝ) (m j : ℤ) :=
  weightedMass n x m j (fun t _ => if t = 0 then 1 else 0)

def countAt (n : ℕ) (x : Var → ℝ) (m j : ℤ) (i : ℕ) :=
  weightedMass n x m j (fun _ r => if r = i then 4^i else 0)

def helperLimit (j : ℤ) : ℝ := if j = 1 then 9/64 else 1/2^(j.toNat+2)

def sepWeight (m : ℤ) (t r : ℕ) : ℝ :=
  let η := if m = 0 then 1 else 0
  (4 : ℝ)^r / (Nat.choose (2*r-t-2*η) (r-η-(if t = 2 then 1 else 0)) : ℝ)

def I4' (x : Var → ℝ) :=
  unmatched x 3 - singleMatch x 3 + 2*(singleMatch x 2 - x .tri)

def I5 (x : Var → ℝ) :=
  unmatched x 4 - singleMatch x 4 + 2*singleMatch x 3 + x .tri

def I6 (x : Var → ℝ) :=
  unmatched x 5 + 2*singleMatch x 4

def H6 (n : ℕ) (x : Var → ℝ) := (pairs n : ℝ)*I6 x / 6

def rankValue (n : ℕ) (x : Var → ℝ) (t r : ℕ) : ℝ :=
  if r = 1 then
    ∑ c ∈ classes.toFinset, if c.1 = (t : ℤ) then frac x c.1 c.2 / 4 else 0
  else
    ∑ c ∈ higherClasses.toFinset,
      if (t,r) ∈ higherRanks n c.1 c.2 then x (.mass c.1 c.2 t r) else 0

def inUnit (z : ℝ) : Prop := 0 ≤ z ∧ z ≤ 1

structure ExchangeProfile (n : ℕ) (x : Var → ℝ) : Prop where
  fracBounds : ∀ m j, inUnit (x (.p m j))
  massBounds : ∀ m j t r, inUnit (x (.mass m j t r))
  exchangeBounds : ∀ t r, inUnit (x (.exchange t r))
  triBounds : inUnit (x .tri)
  rank : ∀ t r, (t,r) ∈ ranks n → x (.exchange t r) = rankValue n x t r
  -- E2
  total : (∑ c ∈ classes.toFinset, frac x c.1 c.2) = 1
  helpers : (∑ c ∈ classes.toFinset, (c.2.natAbs : ℝ)*frac x c.1 c.2) =
    2 * (∑ c ∈ classes.toFinset, if c.1 = 0 then frac x c.1 c.2 else 0)
  orderThree : (pairs n : ℝ) * (frac x 2 (-2) + frac x 2 0) ≤ 1
  -- E3
  separation : ∀ m j, (m,j) ∈ higherClasses →
    weightedMass n x m j (sepWeight m) ≤ frac x m j
  -- E4
  matchTwo : ∀ j, (0,j) ∈ higherClasses → countAt n x 0 j 2 ≤ frac x 0 j
  matchThree : ∀ j, (0,j) ∈ higherClasses →
    countAt n x 0 j 3 + 2*countAt n x 0 j 2 ≤ (3-(j:ℝ))*frac x 0 j
  matchMass : ∀ j, (0,j) ∈ higherClasses → ∀ e : ℝ, e = 0 ∨ e = 3/512 →
    higherMass n x 0 j ≤ (67/256+e)/4*frac x 0 j - e*countAt n x 0 j 3/4 +
      (1/12-67/1024)*countAt n x 0 j 2
  -- E5 through E7
  missingTwo : ∀ j, (-1,j) ∈ higherClasses →
    countAt n x (-1) j 2 ≤ (if 3 ≤ j then 2 else 3)*unmatched x j
  missingMass : ∀ j, (-1,j) ∈ higherClasses → ∀ e : ℝ, e = 0 ∨ e = 3/512 →
    higherMass n x (-1) j ≤ (67/256+e)*unmatched x j - e*countAt n x (-1) j 2
  properLimit : ∀ j, (-1,j) ∈ higherClasses → 1 ≤ j →
    properPart n x (-1) j ≤ helperLimit j * unmatched x j
  properSep : ∀ j, (-1,j) ∈ higherClasses → 1 ≤ j →
    weightedMass n x (-1) j (fun t r =>
      if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0) ≤ unmatched x j
  endpoints : ∀ j, (-1,j) ∈ higherClasses → 2 ≤ j →
    weightedMass n x (-1) j (fun t r =>
      if t = 2 ∨ r < j.toNat then 1 else 0) ≤ 9/64 * unmatched x j
  joint : ∀ j, (-1,j) ∈ higherClasses → 2 ≤ j →
    higherMass n x (-1) j ≤ (9/64 + helperLimit j)*unmatched x j
  -- E8
  siblings : 2*countAt n x 0 1 2 ≤ frac x 0 1 + frac x 1 1 + 2/(pairs n : ℝ)
  -- E9
  triangle : x .tri ≤ singleMatch x 2
  isolated : 2*x .tri ≤ 3*(unmatched x 4-singleMatch x 4)
  last : ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    2^(j+2)*properPart n x (-1) j ≤
      unmatched x j - singleMatch x j + (if j = 2 then x .tri else 0)
  -- E10 folded into I4', I5 and I6 above. E11
  domain : (∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2 = 2 then frac x c.1 c.2 / 3 else 0) ≤ (n:ℝ)/(pairs n : ℝ)
  five : I5 x ≤ (5:ℝ)*↑(n/5)/(pairs n : ℝ)
  six : I6 x ≤ (6:ℝ)*↑(n/6)/(pairs n : ℝ)
  together : n ≤ 13 → (pairs n : ℝ)*(I5 x/5 + I6 x/6) ≤ (↑(n/5):ℝ)
  -- E12
  small : n ≤ 7 → 3*(unmatched x 4-singleMatch x 4) - 2*x .tri + singleMatch x 3 ≤ 0
  noneSix : n ≤ 9 → I6 x ≤ 0
  oneSix : n ≤ 14 → H6 n x ≤ 1
  excludeFive : n ≤ 12 →
    (pairs n : ℝ)*I5 x/5 + ↑(n/5)*H6 n x ≤ (↑(n/5):ℝ)
  pathMin : 10 ≤ n → n ≤ 12 → (12-(n:ℝ))*H6 n x ≤ (pairs n : ℝ)*singleMatch x 4
  pathMax : 10 ≤ n → n ≤ 12 → (pairs n : ℝ)*singleMatch x 4 ≤ 2*H6 n x
  four : n = 10 → (pairs n : ℝ)*I4' x + 8*H6 n x ≤ 8
  three : n = 10 → (pairs n : ℝ)*unmatched x 2 + 27*H6 n x ≤ 30

end
end FormalLayers
end

section -- FormalExchange.Weights
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {m j : ℤ}

def classAvg (A : Finset (ZMod M)) (m j : ℤ) (f : ZMod M → ZMod M → ℝ) : ℝ :=
  (∑ p ∈ classPairs A m j, f p.1 p.2) / (2 * (pairs A.card : ℝ))

def rowWeight (A : Finset (ZMod M)) (f : ℕ → ℕ → ℝ) (b a : ZMod M) : ℝ :=
  ∑ i ∈ higher A b a, f (rowType b a i.1 i.2) i.1.card / 4^i.1.card

def totalHigh (A : Finset (ZMod M)) := rowWeight A (fun _ _ => 1)

end
end FormalExchange
end

section -- FormalExchange.RowMass
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {s : Finset (Inventory M)}

def rMass (s : Finset (Inventory M)) := ∑ i ∈ s, 1 / (4:ℝ)^i.1.card

end
end FormalExchange
end

section -- FormalExchange.Balanced
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Side (M : ℕ) := Inventory M → Finset (ZMod M)

def atRank (s : Finset (Inventory M)) (P : Side M) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)

/-- The only two inputs from the sharp balanced row estimates. -/
structure Sharp (A : Finset (ZMod M)) : Prop where
  twos : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) → (atRank s P 2).card ≤ 3
  bound : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) →
    (∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3/512 →
    (∑ i ∈ s, mass (P i).card (Q i).card) ≤
      67/256 + e - e * (atRank s P 2).card

variable {s : Finset (Inventory M)} {U V : Side M} {z : ZMod M}

end
end FormalExchange
end

section -- FormalCenters.High
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {i j : Inventory M}

def rise : Tags := fun m k => 3 ≤ m ∧ m ≤ 4 ∧ 2 ≤ k ∧ k ≤ 3 ∧ k < m

abbrev flat (A : Finset (ZMod M)) (g : ZMod M) := family A g (band 4 4)
abbrev marked (A : Finset (ZMod M)) (g : ZMod M) := family A g (band 3 2)

def wt (A : Finset (ZMod M)) (g : ZMod M) (i : Inventory M) : ℚ :=
  if i ∈ marked A g then 2 else 1

end
end FormalCenters
end

section -- FormalCenters.Bound
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

structure CenterCosts (A : Finset (ZMod M)) : Prop where
  sharp : Sharp A
  general : ∀ g, Anchor A g → measure (family A g rise) (wt A g) ≤ 135/232
  pinned : ∀ g, Anchor A g → ∀ i ∈ flat A g, i.1.card = 1 →
    measure (family A g rise) (wt A g) ≤ 1/2

variable [NeZero M]

def FewPaths (A : Finset (ZMod M)) : Prop :=
  ∀ c, (domain A c).card = 6 → (starts A c).card ≤ 2

end
end FormalCenters
end

section -- FormalRows.Patterns
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

def Four (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}

structure Pairs (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Fixed A s P Q z where
  board : Board A
  left : ∀ i ∈ s, (P i).card = 2
  right : ∀ i ∈ s, (Q i).card = 2

end
end
end Research.Modulus.SignedRows
end

section -- FormalRows.High
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α ι : Type*} [DecidableEq α] {C T U L R : Finset α}
variable {s : Finset ι} {P Q : ι → Finset α}

end

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

structure High (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (z : ZMod N) : Prop extends Fixed A s P Q z where
  board : Board A
  bal : ∀ i ∈ s, (P i).card = (Q i).card
  big : ∀ i ∈ s, 3 ≤ (P i).card

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Sites
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

def Meets (s : Finset ι) (P Q : ι → Finset α) (X Y : Finset α) : Prop :=
  ∀ i ∈ s, (¬ Disjoint X (Q i)) ∧ (¬ Disjoint Y (P i))

variable [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α} {C T X Y : Finset α}
variable {V : Finset (Finset α)} {i : ι}

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Cell
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

def score (s : Finset ι) (P Q : ι → Finset α) : ℚ := 64 * total s P Q - 20

section
variable {s : Finset ι} {P Q : ι → Finset α} {n : ι → ℕ} {i : ι}

end

variable {N : ℕ} {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Face
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

def siteW (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) : ℚ :=
  score (chosen s P Q C T) (trim C P) (trim C Q)

structure Face (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (z : ZMod N) (n : ι → ℕ) (C : Finset (ZMod N)) (a b c d : ZMod N) :
    Prop extends High A s P Q z where
  letters : Four a b c d
  core : C = {a,b,c,d}
  meets : Meets s P Q {a,b} {c,d}
  original : ∀ i ∈ s, n i = (P i).card

end
end Research.Modulus.SignedRows
end

section -- FormalReduction.Deletion
namespace Research.Modulus.Deletion
open Finset

abbrev Cube {X : Type*} (E : Finset X) := ↥E.powerset

variable {X : Type*} [DecidableEq X] {E : Finset X}

variable {f : Cube E → Cube E} {S T R : Cube E} {i j : X}

end Research.Modulus.Deletion
end

section -- FormalReduction.Comparisons
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j : ZMod N}

variable {f : Cube E → Cube E} {r : Cube E → Step} {R S T : Cube E}

def Feasible (a : Step) : Prop :=
  12 ≤ a.1 ∧ 7*a.2 < a.1 ∧ ¬ Test a 0 ∧ ¬ Test 0 a

instance (a : Step) : Decidable (Feasible a) := by unfold Feasible; infer_instance

/-- The arithmetic condition for the two simultaneous moves. -/
def Joint (a b t : Step) : Prop :=
  Test a b ∧ Test b a ∧ t ≠ a+b ∧ Test t (a+b)

instance (a b t : Step) : Decidable (Joint a b t) := by unfold Joint; infer_instance

end Research.Modulus.Path
end

section -- FormalReduction.Pricing
namespace Research.Modulus.Path

def low : Step := (13,-1)
def red : Step := (12,0)
def high : Step := (15,1)

def primary : List Step := [(12,-1),red,low,(14,0),(15,0),high]

def weight (a : Step) : ℕ :=
  if a = red then 5 else if a = high then 4 else
  if a = (12,-1) ∨ a = (14,0) then 2 else if a = low ∨ a = (15,0) then 1 else 0

def Secondary (a : Step) : Prop := a = (26,2) ∨ a = (29,3)

instance (a : Step) : Decidable (Secondary a) := by unfold Secondary; infer_instance

def cost (a : Step) := a.1 - 16 - 2*a.2

/-- At cost 16 and above reserve five units for secondary receipts. -/
def allowance (a : Step) : ℤ := cost a + weight a - if 16 ≤ cost a then 5 else 0

def boost (a : Step) (k : ℕ) : ℕ :=
  if Secondary a ∧ a.2 < k then 1 else 0

def budget (a : Step) (k : ℕ) : ℚ := (allowance a : ℚ) + boost a k

def largeCap (a : Step) : ℕ := if a = low then 1 else if a = high then 8 else 7

def hit (a b : Step) : ℤ := if Test a b then 1 else 0

/-- Directed tests count additions, and a joint test gives an extra
deletion. For the distinguished first sibling we can use the stronger
equal-type bound when both siblings have type (12,0). -/
def denTwo (first : Bool) (t a b : Step) : ℕ :=
  max (if Joint a b t ∨ (first = true ∧ a = red ∧ b = red) then 2 else 1)
      (hit a b - a.2).toNat

/-- The extra three-way saving is used only for the first sibling
and only on homogeneous triples. -/
def special (first : Bool) (t a b c : Step) : ℕ :=
  if first = true ∧ a = red ∧ b = red ∧ c = red ∧ Joint a b t then 3 else
  if first = true ∧ a = high ∧ b = high ∧ c = high then 2 else 1

def denThree (first : Bool) (t a b c : Step) : ℕ :=
  max (special first t a b c)
    (max (if Joint a b t ∨ Joint a c t then 2 else 1)
      (hit a b + hit a c - a.2).toNat)

def fee (a : Step) (p : ℕ) : ℚ := (weight a : ℚ) / p

def billTwo (t a b : Step) : ℚ :=
  fee a (denTwo true t a b) + fee b (denTwo false t b a)

def billThree (t a b c : Step) : ℚ :=
  fee a (denThree true t a b c) + fee b (denThree false t b a c) +
    fee c (denThree false t c a b)

/-- A finite family of inequalities. All orders of the first,
second and third types are considered, including repetitions. -/
def Fits (t : Step) : Prop :=
  0 ≤ allowance t ∧
  ∀ a ∈ primary, ¬ Test a t →
    (weight a : ℚ) ≤ budget t 1 ∧ (largeCap a : ℚ) ≤ budget t 4 ∧
      ∀ b ∈ primary, ¬ Test b t →
        billTwo t a b ≤ budget t 2 ∧
        ∀ c ∈ primary, ¬ Test c t → billThree t a b c ≤ budget t 3

instance (t : Step) : Decidable (Fits t) := by unfold Fits; infer_instance

def PrimaryFacts (a : Step) : Prop :=
  weight a ≤ 5 ∧ largeCap a ≤ 8 ∧
  (a = high ∨ a.2 ≤ 0) ∧
  (a = low ∨ ∀ b ∈ primary, Test a b) ∧
  (a.2 < 0 ∨ a = high ∨ a = red ∨ a = (14,0) ∨ a = (15,0))

instance (a : Step) : Decidable (PrimaryFacts a) := by unfold PrimaryFacts; infer_instance

end Research.Modulus.Path
end

section -- FormalReduction.PriceCheck
namespace Research.Modulus.Path

def safety (t : Step) : Prop :=
  Feasible t → cost t < 20 →
    Fits t ∧ (cost t < 16 → Test (26,2) t ∧ Test (29,3) t)

instance (t : Step) : Decidable (safety t) := by unfold safety; infer_instance

end Research.Modulus.Path
end

section -- ModulusFurther
namespace Research.Modulus
open Finset

def binaryCoins (r N : ℕ) : Finset (ZMod N) :=
  (range r).image (fun i => (2 : ZMod N) ^ i)

end Research.Modulus
end

section -- FormalReduction.EvenCycle
namespace Research.Modulus
open Finset

variable {N h r : ℕ}

/-- The cyclic part of cycleWithInvolution, written at a generic modulus. -/
def evenCycle (r N : ℕ) : Finset (ZMod N) :=
  (binaryCoins r N).image (fun x => 2*x)

end Research.Modulus
end

section -- FormalReduction.Reduction
namespace Research.Modulus
open Finset

/-- The exception at even length is a binary cycle with its
involution. Using the ambient modulus in both arguments avoids casts. -/
def EvenException {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Even A.card ∧ ∃ h : ℕ, N = 2*h ∧ h+1 = 2^(A.card-1) ∧
    AffineEquivalent A (insert (h : ZMod N) (evenCycle (A.card-1) N))

/-- The noncomputational input needed for boards of at least six
labels. At injective doubling only the odd binary cycle or the even
exception can remain. -/
def InjectiveBaseTheorem : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 6 ≤ A.card → N < 2^A.card →
    Valid A → DoubleInj A →
      (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A

end Research.Modulus
end

section -- FormalCenters.Result
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable [NeZero M]

def BasicForms (A : Finset (ZMod M)) : Prop :=
  (M+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card M)) ∨ EvenException A

end
end FormalCenters
end

section -- FormalDomains.Masks
namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A B : Finset (ZMod M)} {X : Finset ι} {z : ZMod M}

abbrev Rule (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

namespace Masks

end Masks
end
end FormalDomains
end

section -- FormalDomains.Parity
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

abbrev Grid (M : ℕ) := ZMod M × ZMod 2

variable {M : ℕ} {A S T : Finset (ZMod M)} {w : Multiset (ZMod M)}
  {x : Grid M} {m n : ℕ}

section
variable [NeZero M]

end

namespace Frame

end Frame
end
end FormalDomains
end

section -- FormalDomains.Source
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A C D : Finset (ZMod M)} {w : ZMod M} {x : Grid M}

structure Active (A : Finset (ZMod M)) (w : ZMod M) : Prop where
  board : Board A
  shared : 0 ∈ domain A (-w)
  degree : 3 ≤ (domain A (-w)).card

namespace Active

end Active
end
end FormalDomains
end

section -- FormalDomains.Pair
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B C : Finset (ZMod M)} {v z w : ZMod M}
  {X : Finset (Grid M)} {x : Grid M}

structure Pair (A : Finset (ZMod M)) (v z : ZMod M) : Prop where
  a : Active A v
  b : Active A z
  ne : v ≠ z

namespace Pair

end Pair
end
end FormalDomains
end

section -- FormalExchange.Residual
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def remPos (v : ZMod M) (i : Inventory M) := i.1 \ {v}
def remNeg (u : ZMod M) (i : Inventory M) := i.2 \ {u}

structure Residual (A : Finset (ZMod M)) (b a u v : ZMod M) : Prop where
  fixed : Fixed A (higher A b a) (remPos v) (remNeg u) ((u+u)-(v+v))
  bal : ∀ i ∈ higher A b a, (remPos v i).card = (remNeg u i).card
  len : ∀ i ∈ higher A b a, (remPos v i).card + 1 = i.1.card
  shift : (u+u)-(v+v) ≠ 0
  wt : totalHigh A b a = (1/4:ℝ) *
    ((∑ i ∈ higher A b a, mass (remPos v i).card (remNeg u i).card : ℚ):ℝ)

end
end FormalExchange
end

section -- FormalExchange.Children
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Pair (M : ℕ) := ZMod M × ZMod M

variable {p q r : Pair M}

end
end FormalExchange
end

section -- FormalLayers.Layers
namespace FormalLayers

def low (n : ℕ) : ℕ :=
  max 2 (n / 2 - if n ≤ 45 then 5 else if n ≤ 80 then 10 else 13)

def high (n : ℕ) : ℕ := (n+1)/2+1

def lengths (n : ℕ) : List ℕ := List.range' (low n) (high n+1-low n)

def cuts (n : ℕ) : List ℕ := List.range' (low n) (n+1-2*low n)

/-- L2, restoring a common part of the two masks. Guard before subtracting
natural-number indices to implement the zero convention on negative ranks. -/
def restorations (n s t r i : ℕ) : ℕ :=
  if t ≤ i ∧ r+i+2 ≤ s+t then binom (2-t) (i-t) * binom (n+t-2-2*r) (s+t-r-i-2)
  else 0

def momentTerms (n t r s : ℕ) : C :=
  [0,1,2].filterMap fun i =>
    let count := restorations n s t r i
    if count = 0 then none
    else some (e (.moment s i) (-↑(pairs n * 4^r * count)) (2^n))

/-- The factor 4^r reverses the mass normalization in R. -/
def edgeTerms (n r k : ℕ) : C :=
  if r+1 ≤ k ∧ k+r+1 ≤ n then
    let num : ℤ := ↑(4^r * binom (n-2*r-2) (k-r-1))
    let den := binom (n-2) (k-1)
    (if 2*k ≤ n then [e (.complement k) (-num) den] else []) ++
    (if low n < k then [e (.deletion k) (r*num) den] else [])
  else []

def exchangeTerms (n t r : ℕ) : C :=
  [e (.rank t r) (-1)] ++
  (lengths n).flatMap (momentTerms n t r) ++
  (if t = 0 then (cuts n).flatMap (edgeTerms n r) else [])

def exchangeBlocks (n : ℕ) : List Part :=
  (ranks n).map fun z => .scalar (.exchange z.1 z.2) (exchangeTerms n z.1 z.2)

/-- L1 and its parity strengthening, the support bound, and L3. -/
def uTerms (n s : ℕ) : C :=
  [e (.support s) (-1)] ++
  (if low n ≤ n-s ∧ n-s ≤ high n then
    [e (.opposite (min s (n-s))) (if 2*s = n then 2 else 1)] else []) ++
  (if 2*s = n then [e .middle 2] else []) ++
  (if low n < s then [e (.growth s) (-1)] else []) ++
  (if s < high n then [e (.growth (s+1)) 1] else [])

/-- L4 through L6. -/
def qTerms (n k : ℕ) : C :=
  [e (.complement (min k (n-k))) (if 2*k = n then -2 else -1)] ++
  (if k < high n then
    [e (.uses (k+1)) (-↑(n * binom (n-1) (k-1) * (n-k))) (2^n)] else []) ++
  (if low n < k then [e (.deletion k) ↑(k-1)] else []) ++
  (if k < n-low n then [e (.deletion (k+1)) (-(k : ℤ))] else [])

def vacancyBlocks (n s : ℕ) : List Part :=
  if low n < s then
    (List.range' 1 (n-s+1)).map fun x =>
      .scalar (.vacancy s x) [e (.vacant s x) n, e (.growth s) 1, e (.uses s) ↑(n*x)]
  else []

/-- The pivot tails are deliberately local to three exceptional sizes. -/
def tailTerms (n s x y : ℕ) : C :=
  (if n = 7 ∧ s = 4 ∧ 3 ≤ x then [e .tail7x (-1)] else []) ++
  (if n = 7 ∧ s = 4 ∧ 3 ≤ y then [e .tail7y (-1)] else []) ++
  (if n = 10 ∧ s = 5 ∧ 4 ≤ x then [e .tail10a (-1)] else []) ++
  (if n = 10 ∧ s = 5 ∧ 3 ≤ x ∧ 1 ≤ y then [e .tail10b (-1)] else []) ++
  (if n = 10 ∧ s = 6 ∧ 4 ≤ x then [e .tail10c (-1)] else []) ++
  (if n = 12 ∧ s = 6 ∧ 4 ≤ x then [e .tail12 (-1)] else [])

/-- Constant terms at a given plain pivot count. The only possible change
with y in this column is the extra occupied position at x+y ≥ 2. -/
def zConst (n s x y : ℕ) : C :=
  [e (.support s) 1, e (.plain s) x, e (.moment s 0) (pairs x)] ++
  (if low n < s ∧ 1 ≤ x then
    [e (.vacant s x) (↑(x+(s-2)) - (n : ℤ) + if 2 ≤ x+y then 1 else 0)]
   else [])

def zSingle (n s x y : ℕ) : Part :=
  .scalar (.Z s x y) (zConst n s x y ++
    [e (.triple s) y, e (.moment s 1) ↑(x*y), e (.moment s 2) (pairs y)] ++
    tailTerms n s x y)

def zRun (n s x start count : ℕ) : Part :=
  .run start count (.Z s x) (zConst n s x start)
    [e (.triple s) 1, e (.moment s 1) x] [e (.moment s 2) 1 2]

def zSlice (n s x : ℕ) : List Part :=
  let first := if x = 0 then 1 else 0
  let count := n+1-x-first
  if n = 7 ∨ n = 10 ∨ n = 12 then
    (List.range' first count).map (zSingle n s x)
  else if x = 1 then [zSingle n s x 0, zRun n s x 1 (n-x)]
  else [zRun n s x first count]

def zBlocks (n s : ℕ) : List Part :=
  if s = 2 then [zSingle n s 1 0]
  else (List.range (n-s+2)).flatMap (zSlice n s)

def layerBlocks (n s : ℕ) : List Part :=
  .scalar (.U s) (uTerms n s) :: (vacancyBlocks n s ++ zBlocks n s)

/-- Negatives of the right-hand sides, including the fixed value of ρ. -/
def layerConstant (n s : ℕ) : C :=
  let N : ℕ := 2^n
  let h := s-2
  let opp : ℤ := ↑(binom n s) + 1 - (N : ℤ)
  [e (.plain s) (-↑(n * binom (n-1) h)) N] ++
  (if 1 ≤ h then [e (.triple s) (-↑(n * binom (n-1) (h-1))) N] else []) ++
  (if s ≤ n-s ∧ n-s ≤ high n then [e (.opposite s) opp N] else []) ++
  (if 2*s = n then [e .middle (opp+1) N] else []) ++
  (if low n < s then [e (.growth s) (binom (n-1) h) N] else [])

def constants (n : ℕ) : C :=
  profileConstant n ++ (lengths n).flatMap (layerConstant n) ++
  ((cuts n).filter fun k => decide (2*k ≤ n)).map fun k => e (.complement k) 1

def matrix (n : ℕ) : System Row Var :=
  ⟨Row.eqn, constants n, profileBlocks n ++ exchangeBlocks n ++
    (lengths n).flatMap (layerBlocks n) ++ (cuts n).map fun k => .scalar (.q k) (qTerms n k)⟩

/-- Bounded, normalized fractions satisfying the displayed profile and layer
constraints in sections 6 and 8. This condition is the interface still needed
from the combinatorial argument. -/
def Profile (n : ℕ) (x : Var → ℝ) : Prop := (matrix n).Feasible x

end FormalLayers
end

section -- FormalLayers.Indices
namespace FormalLayers
open Finset
variable {n s k t r : ℕ}

abbrev lengthSet (n : ℕ) := (lengths n).toFinset
abbrev cutSet (n : ℕ) := (cuts n).toFinset
abbrev above (n : ℕ) := (lengthSet n).filter (low n < ·)
abbrev firstHalf (n : ℕ) := (lengthSet n).filter (fun s => s ≤ n-s ∧ n-s ≤ high n)
abbrev cutHalf (n : ℕ) := (cutSet n).filter (fun k => 2*k ≤ n)
abbrev afterCut (n : ℕ) := (cutSet n).filter (low n < ·)
abbrev xSet (n s : ℕ) := (List.range' 1 (n-s+1)).toFinset

end FormalLayers
end

section -- FormalLayers.Data
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

def N (n : ℕ) : ℝ := (2:ℝ)^n

/-- Sums of ordinary masks. -/
def ordinary (A : Finset G) (s : ℕ) : Finset G :=
  (A.powersetCard s).image (fun S => S.val.sum)

def plain (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  pivots A (z,s)

def triple (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun b => ∃ V : Finset G, V ⊆ A ∧ b ∈ V ∧ dblStamp b V = (z,s)

def unused (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => ¬ Used A a (z,s)

def unusedNum (A : Finset G) (k : ℕ) : ℕ :=
  ∑ S ∈ A.powersetCard k, ∑ b ∈ S, (unused A (k+1) (stamp S b).1).card

def sampleSize (n k : ℕ) : ℕ := n * (n-1) * (n-2).choose (k-1)

def qValue (A : Finset G) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k < A.card then (unusedNum A k : ℝ) / sampleSize A.card k else 0

variable [Fintype G]

def sums (A : Finset G) (s : ℕ) : Finset G :=
  univ.filter fun z => ∃ w : Multiset G, FormalCuts.Supported A w ∧ wordVal w = (z,s)

/-- By uniqueness these are exactly the sums with a repeated representative. -/
def repeated (A : Finset G) (s : ℕ) : Finset G := sums A s \ ordinary A s

def bucket (A : Finset G) (s x y : ℕ) : Finset G :=
  (repeated A s).filter fun z => (plain A s z).card = x ∧ (triple A s z).card = y

def vacancyNum (A : Finset G) (s x : ℕ) : ℕ :=
  ∑ z ∈ repeated A s with (plain A s z).card = x, (unused A s z).card

def uValue (A : Finset G) (s : ℕ) : ℝ :=
  ((repeated A s).card : ℝ) / N A.card

def zValue (A : Finset G) (s x y : ℕ) : ℝ :=
  ((bucket A s x y).card : ℝ) / N A.card

def vValue (A : Finset G) (s x : ℕ) : ℝ :=
  (vacancyNum A s x : ℝ) / (A.card * N A.card)

/-- The exchange and length coordinates are fixed by the actual set. -/
def withLayers (A : Finset G) (x : Var → ℝ) : Var → ℝ
  | .exchange t r => exchangeMass A t r
  | .U s => uValue A s
  | .q k => qValue A k
  | .vacancy s i => vValue A s i
  | .Z s i j => zValue A s i j
  | v => x v

end
end FormalLayers
end

section -- FormalLayers.Coincidence
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A C P Q U V : Finset G} {z a b : G} {s i : ℕ}

abbrev MaskParts (G : Type*) := Σ _ : Finset G × Finset G, Finset G

variable [AddCommGroup G]

variable [Fintype G]

end
end FormalLayers
end

section -- FormalLayers.Ordered
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A B P T : Finset G} {a b : G}

def localMoment (i x y : ℕ) :=
  if i = 0 then pairs x else if i = 1 then x*y else if i = 2 then pairs y else 0

variable [AddCommGroup G] [Fintype G]

end
end FormalLayers
end

section -- FormalLayers.FirstMoments
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

def tripleCount (n h : ℕ) := if h = 0 then 0 else n*(n-1).choose (h-1)

end
end FormalLayers
end

section -- FormalLayers.Buckets
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {n s x y k : ℕ}

def xySet (n s : ℕ) :=
  (range (n-s+2) ×ˢ range (n+1)).filter fun p =>
    0 < p.1 + p.2 ∧ p.1+p.2 ≤ n ∧ (s = 2 → p.1 = 1 ∧ p.2 = 0)

def minUsed (s x y : ℕ) := x+(s-2)+(if 2 ≤ x+y then 1 else 0)

variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {z : G}

variable [Fintype G]

end
end FormalLayers
end

section -- FormalLayers.CutMoments
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {a b : G} {n k t r : ℕ}

def edgeChoices (n k t r : ℕ) :=
  if t = 0 ∧ r+1 ≤ k ∧ k+r+1 ≤ n then (n-2*r-2).choose (k-r-1) else 0

end
end FormalLayers
end

section -- FormalLayers.LengthProfile
namespace FormalLayers
open Finset
noncomputable section

def freqZ (n : ℕ) (x : Var → ℝ) (s : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ xySet n s, f p.1 p.2 * x (.Z s p.1 p.2)

def exchangeMoment (n : ℕ) (x : Var → ℝ) (s i : ℕ) : ℝ :=
  ∑ tr ∈ (ranks n).toFinset,
    ((pairs n:ℝ) * 4^tr.2 * (restorations n s tr.1 tr.2 i:ℝ) / N n) *
      x (.exchange tr.1 tr.2)

def edgeFreq (n : ℕ) (x : Var → ℝ) (k : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ tr ∈ (ranks n).toFinset,
    ((f tr.2:ℝ) * 4^tr.2 * (edgeChoices n k tr.1 tr.2:ℝ) /
      ((n-2).choose (k-1):ℝ)) * x (.exchange tr.1 tr.2)

def vacCost (n : ℕ) (x : Var → ℝ) (s i : ℕ) : ℝ :=
  freqZ n x s (fun a b => if a=i then (minUsed s a b:ℝ) - n else 0)

def useScale (n s : ℕ) : ℝ :=
  (n:ℝ) * (n-1).choose (s-2) * (n-(s-1):ℕ) / N n

def tailFreq (n : ℕ) (x : Var → ℝ) (s a b : ℕ) : ℝ :=
  freqZ n x s (fun i j => if a ≤ i ∧ b ≤ j then 1 else 0)

structure LengthProfile (n : ℕ) (x : Var → ℝ) : Prop where
  uBounds : ∀ s, inUnit (x (.U s))
  zBounds : ∀ s i j, inUnit (x (.Z s i j))
  vBounds : ∀ s i, inUnit (x (.vacancy s i))
  qBounds : ∀ k, inUnit (x (.q k))
  -- L1
  opposite : ∀ s ∈ firstHalf n, x (.U s) + x (.U (n-s)) + ((n.choose s:ℝ)+1)/N n ≤ 1
  middle : ∀ s ∈ lengthSet n, 2*s = n → 2*x (.U s) + ((n.choose s:ℝ)+2)/N n ≤ 1
  support : ∀ s ∈ lengthSet n, freqZ n x s (fun _ _ => 1) ≤ x (.U s)
  -- first and second moments
  plain : ∀ s ∈ lengthSet n, freqZ n x s (fun i _ => i) =
    (n:ℝ)*(n-1).choose (s-2) / N n
  triple : ∀ s ∈ lengthSet n, freqZ n x s (fun _ j => j) =
    (tripleCount n (s-2):ℝ) / N n
  moment : ∀ s ∈ lengthSet n, ∀ i ∈ ({0,1,2}:Finset ℕ),
    freqZ n x s (fun a b => localMoment i a b) = exchangeMoment n x s i
  -- L3 and L4
  vacant : ∀ s ∈ above n, ∀ i ∈ xSet n s, (n:ℝ) * x (.vacancy s i) + vacCost n x s i ≤ 0
  growth : ∀ s ∈ above n,
    x (.U (s-1)) + ((n-1).choose (s-2):ℝ)/N n +
      (∑ i ∈ xSet n s, x (.vacancy s i)) ≤ x (.U s)
  uses : ∀ s ∈ above n, (∑ i ∈ xSet n s, (n:ℝ)*i*x (.vacancy s i)) =
    useScale n s * x (.q (s-1))
  -- L5 and L6
  complement : ∀ k ∈ cutHalf n,
    1 ≤ x (.q k) + x (.q (n-k)) + edgeFreq n x k (fun _ => 1)
  deletion : ∀ k ∈ afterCut n,
    ((k-1:ℕ):ℝ)*x (.q k) + edgeFreq n x k id ≤ ((k-1:ℕ):ℝ)*x (.q (k-1))

structure TailProfile (n : ℕ) (x : Var → ℝ) : Prop where
  tail7x : n = 7 → 21 * x .tri / N n ≤ tailFreq n x 4 3 0
  tail7y : n = 7 → 7 * x .tri / N n ≤ tailFreq n x 4 0 3
  tail10a : n = 10 → 4 * H6 n x / N n ≤ tailFreq n x 5 4 0
  tail10b : n = 10 → 10 * H6 n x / N n ≤ tailFreq n x 5 3 1
  tail10c : n = 10 → 8 * H6 n x / N n ≤ tailFreq n x 6 4 0
  tail12 : n = 12 →
    (36 * H6 n x - 10 * (pairs n:ℝ) * singleMatch x 4) / N n ≤ tailFreq n x 6 4 0

end
end FormalLayers
end

section -- FormalLayers.TailCenters
namespace FormalLayers
open Finset FormalExchange
noncomputable section

structure TailCenters {M : ℕ} (A : Finset (ZMod M)) (x : Var → ℝ) : Prop where
  triangle : A.card = 7 → 0 < x .tri → 21 * x .tri ≤ 3 ∧
    ∃ c, (domain A c).card = 5 ∧ (triangles A c).card = 3 ∧
      ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c
  six : (A.card = 10 ∨ A.card = 12) → 0 < H6 A.card x →
    ∃ c, (domain A c).card = 6 ∧
      (∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c) ∧
      (((domain A c).filter (fun b => step c b ∈ domain A c)).card:ℝ) =
        (pairs A.card:ℝ) * singleMatch x 4 ∧ H6 A.card x = 1

end
end FormalLayers
end

section -- FormalLayers.TailTests
namespace FormalLayers
open Finset

abbrev Graph := Finset (ℕ × ℕ)

def inputs (E : Graph) (W : Finset ℕ) := (E.filter (fun e => e.2 ∈ W)).image Prod.fst

def witnessesTail (E : Graph) (n s a b k : ℕ) (B : Finset (Finset ℕ)) : Prop :=
  k ≤ B.card ∧ ∀ W ∈ B, W ⊆ range n ∧ W.card+1 = s ∧
    a ≤ (inputs E W \ W).card ∧ b ≤ (inputs E W ∩ W).card

instance (E : Graph) (n s a b k : ℕ) (B : Finset (Finset ℕ)) :
    Decidable (witnessesTail E n s a b k B) := by
  unfold witnessesTail
  infer_instance

end FormalLayers
end

section -- FormalLayers.Tape
namespace FormalLayers

def Limit.number : Limit → ℕ
  | .separation => 0
  | .twos => 1
  | .threes => 2
  | .mass => 3
  | .slope => 4
  | .proper => 5
  | .properSep => 6
  | .endpoint => 7
  | .joint => 8

def layerStart (n s : ℕ) := 320 + (n+11)*(s-low n)

def edgeStart (n k : ℕ) := layerStart n (high n+1) + 2*(k-low n)

def Row.slot (n : ℕ) : Row → ℕ
  | .total => 0
  | .helpers => 1
  | .orderThree => 2
  | .siblings => 3
  | .domain => 4
  | .triangle => 5
  | .isolated => 6
  | .last j => 7 + (j-2)
  | .five => 10
  | .six => 11
  | .together => 12
  | .small => 13
  | .noneSix => 14
  | .oneSix => 15
  | .excludeFive => 16
  | .pathMin => 17
  | .pathMax => 18
  | .four => 19
  | .three => 20
  | .middle => 21
  | .tail7x => 22
  | .tail7y => 23
  | .tail10a => 24
  | .tail10b => 25
  | .tail10c => 26
  | .tail12 => 27
  | .cap m j kind => 32 + 9*(8*(m+1).toNat+(j+2).toNat) + kind.number
  | .rank t r => 144 + t*52 + r
  | .opposite s => layerStart n s
  | .support s => layerStart n s + 1
  | .plain s => layerStart n s + 2
  | .triple s => layerStart n s + 3
  | .moment s i => layerStart n s + 4 + i
  | .growth s => layerStart n s + 7
  | .uses s => layerStart n s + 8
  | .vacant s x => layerStart n s + 9 + x
  | .complement k => edgeStart n k
  | .deletion k => edgeStart n k + 1

abbrev Tape := List ℕ

def fetch : Tape → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, k+1 => fetch xs k

def unpack (data : Tape) (i : ℕ) : ℤ :=
  let word := fetch data (i/64)
  let d := word / (2^(52*(i%64))) % (2^52)
  if d%2 = 0 then Int.ofNat (d/2) else -(Int.ofNat (d/2+1))

def read (n : ℕ) (data : Tape) : Row → ℤ :=
  fun row => unpack data (row.slot n)

def pass (n : ℕ) (data : Tape) : Bool :=
  decide (0 < (matrix n).score (read n data))

end FormalLayers
end

section -- FormalReduction.Small
namespace Research.Modulus.Small
open Finset

/-- Cyclic rotation before discarding unused high bits. -/
def shiftMask (N mask a : ℕ) : ℕ :=
  (mask <<< a) ||| (mask >>> (N-a))

def shifts (N mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => shiftMask N mask a ||| shifts N mask xs

def layer (N : ℕ) (xs : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => shifts N (layer N xs k) xs

def accepts (N : ℕ) (xs : List ℕ) : Bool :=
  xs.all (fun a => !(layer N (xs.erase a) xs.length).testBit (xs.sum % N))

/-- Enumerate anchored lists of length k+1 in increasing order,
rejecting an extension as soon as its current prefix is invalid. -/
def anchored (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[0]]
  | k+1 => (anchored N k).flatMap fun pre =>
      let lo := pre.getLast?.getD 0 + 1
      (List.range' lo (N-lo)).filterMap fun x =>
        let l := pre ++ [x]
        if accepts N l then some l else none

/-- Witness an affine image of the first powers. The images of the
first two powers determine the multiplier. -/
def binaryTest (N : ℕ) (xs : List ℕ) : Bool :=
  xs.any fun y => xs.any fun z =>
    let u := (z + N - y) % N
    Nat.gcd u N == 1 && (List.range xs.length).all (fun i => (u*(2^i-1)+y)%N ∈ xs)

/-- Each lower label has two possible representatives. -/
def choices (m : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => (choices m xs).flatMap fun ys => [x::ys, (x+m)::ys]

/-- After translating a split to zero, its upper mate m must also
be present. The list chosen here represents the labels other than m. -/
def liftTest (m : ℕ) (xs : List ℕ) : Bool :=
  (choices m xs).any fun ys => accepts (2*m) (m::ys)

/-- For five labels we need to classify only those boards which
come from a valid six-label board with a split at zero. -/
def classified (m : ℕ) : Bool :=
  (anchored m 4).all fun xs => binaryTest m xs || !liftTest m xs

/-- All direct small minima only require emptiness. -/
def emptyRange (k a c : ℕ) : Bool :=
  (List.range' a c).all fun N => (anchored N k).isEmpty
end Research.Modulus.Small
end

section -- FormalSteps.Types
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

abbrev degree (A : Finset (ZMod M)) (c b : ZMod M) :=
  (helpers A b (step c b)).card

end
end FormalSteps
end

section -- FormalSteps.Degree
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

def skipped (A : Finset (ZMod M)) (c b : ZMod M) :=
  1 + (if b ∈ starts A c then 1 else 0) + (if b ∈ ends A c then 1 else 0)

def sectionAt (A : Finset (ZMod M)) (c : ZMod M) (m : ℤ) (j : ℕ) :=
  (domain A c).filter fun b => step c b ≠ b ∧ matchType A b (step c b) = m ∧ degree A c b = j

end
end FormalSteps
end

section -- FormalSteps.Shapes
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

def initial (A : Finset (ZMod M)) (c : ZMod M) := starts A c \ ends A c

def middle (A : Finset (ZMod M)) (c : ZMod M) := starts A c ∩ ends A c

def atSize (A : Finset (ZMod M)) (c : ZMod M) (r : ℕ) (S : Finset (ZMod M)) :=
  if (domain A c).card = r then S else ∅

variable {j : ℕ}

end
end FormalSteps
end

section -- FormalSteps.Frequencies
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r j : ℕ}

def amount (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) : ℝ :=
  ∑ c : ZMod M, ((atSize A c r (F c)).card:ℝ)

abbrev isolatedCount (A : Finset (ZMod M)) := amount A (isolated A)
abbrev pathCount (A : Finset (ZMod M)) := amount A (initial A)

end
end FormalSteps
end

section -- FormalSteps.Weight
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

def paid (x : Var → ℝ) :=
  ∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2 = 2 then frac x c.1 c.2 / 3 else 0

variable [NeZero M]

end
end FormalSteps
end

section -- FormalSteps.Packing
namespace FormalSteps
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M} {r : ℕ}

structure Packing (A : Finset (ZMod M)) : Prop where
  incidence : ∀ b, (Finset.univ.filter (fun c =>
    b ∈ domain A c ∧ 3 ≤ (domain A c).card)).card ≤ 3
  separation : ∀ {c d}, c ≠ d → 4 ≤ (domain A c).card → 3 ≤ (domain A d).card →
    Disjoint (domain A c) (domain A d)

end
end FormalSteps
end

section -- FormalSteps.Layout
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {d : ZMod M}

def Exclusive (A : Finset (ZMod M)) : Prop :=
  ∀ {c d}, c ≠ d → (domain A c).card = 6 →
    ((domain A d).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
    ((domain A d).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨
    ((domain A d).card = 4 ∧ A.card = 10) → False

structure Layout (A : Finset (ZMod M)) : Prop where
  board : Board A
  size : 2 ≤ A.card
  noFour : NoFour A
  six : SixBound A
  few : FewPaths A
  pack : Packing A
  exclusive : Exclusive A

namespace Layout
variable (h : Layout A)
include h

end Layout
end
end FormalSteps
end

end Renneson


