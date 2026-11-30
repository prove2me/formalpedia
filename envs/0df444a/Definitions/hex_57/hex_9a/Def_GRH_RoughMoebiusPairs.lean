-- Prove2me | Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
-- name    : GRH_RoughMoebiusPairs
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T17:33:29.650805+00:00
-- url     : https://prove2.me/theorems/579a385b-2648-50af-9200-c8e80d14a853
-- title:
--   Grouping balanced Möbius products and pairing them in a residue class
-- statement:
--   At cutoff V, group the long-factor sum by its integer product n. The coefficient is μ(n)−2·1[n≤V]μ(n) plus the sum of μ(d)μ(e) for d,e≤V with de dividing n. A base n is greater than V and satisfies pn≤N. It has a small-prime core b with both rad(b) and rad(pb) at most V, p does not divide n, and the coprime factor n/b has only prime factors above V. Remove these bases and their multiples by p. Center the sum on the complement by the original harmonic main term.
-- source:
--   Formalized for the centered Möbius progression theorem and its balanced-factor estimate on Prove2Me. Uses the preceding balanced Möbius definition and elementary divisor convolution.

import Definitions.hex_4e.hex_4b.Def_GRH_BalancedMoebius

namespace GRH.RoughMoebiusPairs
open Finset GRH.BalancedMoebius
noncomputable section
open scoped Classical

def rough (V n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → V < p

def box (V n : ℕ) : ℝ := ∑ d ∈ Ioc 0 V, mu d *
  ∑ e ∈ Ioc 0 V, if d*e ∣ n then mu e else 0

/-- The contribution of all balanced factorizations of the same product. -/
def coef (V n : ℕ) : ℝ := mu n - 2*(if n ≤ V then mu n else 0) + box V n

def term {q : ℕ} (a : ZMod q) (V n : ℕ) : ℝ := if (n:ZMod q)=a then coef V n else 0

/-- A base whose contribution has the opposite sign after multiplication by p. -/
def pairable (p V n : ℕ) : Prop := p ≤ V ∧ ¬p ∣ n ∧
  ∃ b ∈ n.divisors, b.Coprime (n/b) ∧ rough V (n/b) ∧ rad b ≤ V ∧ rad (p*b) ≤ V

def bases (p V N : ℕ) : Finset ℕ := (Ioc V (N/p)).filter (pairable p V)

def removed (p V N : ℕ) : Finset ℕ := bases p V N ∪ (bases p V N).image (p*·)

def mass {q : ℕ} (a : ZMod q) (p V N : ℕ) : ℝ := ∑ n ∈ bases p V N, |term a V n|

def retained (q : ℕ) [NeZero q] (a : ZMod q) (p V N : ℕ) : ℝ :=
  (∑ n ∈ Ioc 0 N \ removed p V N, term a V n) - mainTerm q N V V

def primeBlock {q : ℕ} (a : ZMod q) (V x : ℕ) : Finset ℕ :=
  (Ioc V x).filter (fun r => r.Prime ∧ (r:ZMod q)=a)

def cofinalRetained : Prop := ∀ b : ℕ, ∃ k : ℕ, b≤k ∧ ∃ p : ℕ, p.Prime ∧
  (p:ZMod (FactorialMoebius.level k))=1 ∧
  ∀ a : ZMod (FactorialMoebius.level k), IsUnit a → ∃ C : ℝ, 0≤C ∧ ∀ u : ℕ,
    retained (FactorialMoebius.level k) a p u.sqrt (u^2) ≤ C*((u:ℝ)^2+1)^(FactorialMoebius.exponent k)

end
end GRH.RoughMoebiusPairs


