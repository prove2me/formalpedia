-- Prove2me | Definitions.hex_37.hex_5d.Def_GRH_MaximalMoebius
-- name    : GRH_MaximalMoebius
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T15:00:20.541434+00:00
-- url     : https://prove2.me/theorems/375df085-f22e-4693-b0ee-fa41d349119d
-- title:
--   Prime residue classes and the Möbius residual at a square cutoff
-- statement:
--   For a finite set of primes P, form all pairs (p,a) with a modulo p. At a square v² write R_q(a,v) for the Möbius prefix in the class a plus (v H_q(v))²/q, where H_q is the reduced harmonic Möbius sum. The deviation is R_p(a,v) minus R_1(0,v)/p. An exceptional class is counted once if any allowed square satisfies its test. The module also defines translated interval deviations, the quantitative energy bound, and the iterated-logarithm weight.
-- source:
--   Masullo RH specialization, following the square sampling criterion https://prove2.me/theorems/5cb8dc52-a859-486d-b1ac-6309be44f966 and its open arithmetic input https://prove2.me/theorems/8f1eac04-7aab-4f57-af67-fd81727d6431. The residue prefixes and reduced harmonic sums are the published GRH definitions. The square residual matches the expression in the sampled arithmetic input.

import Definitions.hex_89.hex_6f.Def_GRH_OneSidedMoebius
import Mathlib.Data.Finset.Sigma

namespace GRH.MaximalMoebius
open Finset
noncomputable section

abbrev PrimeClass := (p : Nat.Primes) × ZMod p.val

/-- The complete residue rows of the selected primes. -/
def classes (P : Finset Nat.Primes) : Finset PrimeClass :=
  P.sigma fun p => haveI : NeZero p.val := ⟨p.property.ne_zero⟩; univ

/-- A translated residue prefix with the mean over all residue classes subtracted. -/
def intervalDeviation (i : PrimeClass) (h L : ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range L, if ((h+k:ℕ):ZMod i.1.val)=i.2 then c k else 0) -
    (∑ k ∈ range L, c k)/(i.1.val:ℝ)

/-- The arithmetic residual in the square sampling criterion. -/
def squareResidual (q : ℕ) [NeZero q] (a : ZMod q) (v : ℕ) : ℝ :=
  GRH.OneSidedMoebius.residue a (v^2) + ((v:ℝ)*GRH.reducedMoebiusHarmonic q v)^2/q

def primeResidual (i : PrimeClass) (v : ℕ) : ℝ :=
  haveI : NeZero i.1.val := ⟨i.1.property.ne_zero⟩
  squareResidual i.1.val i.2 v

def relativeResidual (i : PrimeClass) (v : ℕ) : ℝ :=
  primeResidual i v - squareResidual 1 0 v/(i.1.val:ℝ)

/-- A class is counted once if any square up to the cutoff satisfies the predicate. -/
def exceptionalClasses (P : Finset Nat.Primes) (X : ℕ) (test : PrimeClass → ℕ → Prop) :
    Finset PrimeClass := by
  classical
  exact (classes P).filter fun i => ∃ v : ℕ, v^2 ≤ X ∧ test i v

def energyBound (Q J : ℕ) : ℝ :=
  let X := (2:ℝ)^J
  2*(2*((J:ℝ)+1)*Q*Real.sqrt X+8*X)^2+8*X^2/Q

def endpointWeight (c : ℝ) (N : ℕ) : ℝ :=
  let L := 1+Real.log ((N:ℝ)+1)
  Real.exp (c*(L/(1+Real.log L))^(3/5:ℝ))

end
end GRH.MaximalMoebius


