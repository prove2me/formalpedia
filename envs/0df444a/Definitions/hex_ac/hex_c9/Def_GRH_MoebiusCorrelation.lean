-- Prove2me | Definitions.hex_ac.hex_c9.Def_GRH_MoebiusCorrelation
-- name    : GRH_MoebiusCorrelation
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T16:19:14.995953+00:00
-- url     : https://prove2.me/theorems/acc9a68b-9564-438d-a881-0fb8d2e09bfe
-- title:
--   A long-shift correlation of Möbius coefficients at dyadic scale
-- statement:
--   For D=2^j, take the Gram kernel of the finite normalized binomial weights. The energy sums squared moments over all orders below the cutoff and all reduced classes modulo q. The far correlation is the explicit signed sum over ordered pairs in a common reduced class whose quotient indices differ by more than H. All kernel weights are rational and nonnegative. The fixed band H=2^floor(sqrt(j)) gives a signed scalar computable from q and j alone.
-- source:
--   Developed for the Masullo RH specialization and the centered Möbius progression theorem on Prove2Me. Finite Möbius progressions and binomial generating functions.

import Definitions.hex_7a.hex_57.Def_GRH_BinomialMoebius
import Definitions.hex_74.hex_43.Def_GRH_FactorialMoebius

namespace GRH.MoebiusCorrelation
open Finset GRH.BinomialMoebius
noncomputable section

def w (j n k : ℕ) : ℝ := weight (center j) (radius j) n k

def row (j n m : ℕ) : ℝ := ∑ k ∈ range (length j), w j n k*w j m k

def coeff {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0

def coeffMoment {q : ℕ} (a : ZMod q) (j k : ℕ) : ℝ :=
  ∑ n ∈ range (length j), coeff a n*w j n k

def unitClasses (q : ℕ) [NeZero q] : Finset (ZMod q) := univ.filter IsUnit

/-- Sum of the squares of all finite moments in every reduced class. -/
def energy (q : ℕ) [NeZero q] (j : ℕ) : ℝ :=
  ∑ a ∈ unitClasses q, ∑ k ∈ range (length j), (coeffMoment a j k)^2

def sameUnit (q n m : ℕ) : Prop := (n:ZMod q)=(m:ZMod q) ∧ IsUnit (n:ZMod q)

/-- With equal residues, a difference of one in the quotients means a shift by q. -/
def distant (q H n m : ℕ) : Prop := n/q+H<m/q ∨ m/q+H<n/q

/-- A signed finite sum over ordered pairs in the same reduced class. -/
def far (q : ℕ) [NeZero q] (j H : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ range (length j), ∑ m ∈ range (length j),
    if sameUnit q n m ∧ distant q H n m then
      (ArithmeticFunction.moebius n:ℝ)*(ArithmeticFunction.moebius m:ℝ)*row j n m else 0

def bandWidth (j : ℕ) (σ : ℝ) : ℕ := ⌊(scale j:ℝ)^(2*σ-1)⌋₊

def correlationBound (q : ℕ) [NeZero q] (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ, far q j (bandWidth j σ) ≤ C*(scale j:ℝ)^(2*σ)

/-- An integer cutoff shared by every exponent at the same scale. -/
def fixedWidth (j : ℕ) : ℕ := 2^(Nat.sqrt j)

def fixedBound (q : ℕ) [NeZero q] (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ, far q j (fixedWidth j) ≤ C*(scale j:ℝ)^(2*σ)

/-- Outside this range the unsigned geometric majorant already gives the desired power. -/
def needsBound (q j : ℕ) (σ : ℝ) : Prop :=
  (q:ℝ) < (scale j:ℝ)^(2-2*σ)*(center j+radius j)^(q*fixedWidth j)

def restrictedBound (q : ℕ) [NeZero q] (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ, needsBound q j σ → far q j (fixedWidth j) ≤ C*(scale j:ℝ)^(2*σ)

def cofinalCorrelation : Prop := ∀ b : ℕ, ∃ k : ℕ, b≤k ∧
  restrictedBound (GRH.FactorialMoebius.level k) (GRH.FactorialMoebius.exponent k)

end
end GRH.MoebiusCorrelation


