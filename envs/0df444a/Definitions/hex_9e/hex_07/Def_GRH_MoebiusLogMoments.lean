-- Prove2me | Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
-- name    : GRH_MoebiusLogMoments
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T07:52:27.015728+00:00
-- url     : https://prove2.me/theorems/9e07e783-303b-5b91-883a-63c2fb5044e1
-- title:
--   Logarithmic weights, reduced progressions, and the moments of the centered Möbius sum
-- statement:
--   Write L(n)=1+log(n+1) and R(n)=sqrt(L(n)). A reduced or unrestricted estimate of order k bounds each absolute Möbius progression sum times R(n)^k by Cn uniformly over positive moduli. The reciprocal estimate bounds the coprime harmonic sum times R(n)^k by C sqrt(q). The k-th moment of the centered bilinear sum is the supremum over n of |B(q,a,n)| log(n+1)^k/(n+1). The half-disk condition requires these coefficients to be bounded at each order and the factorial-normalized moment series to converge for each 0<t<1/2.
-- source:
--   Supporting the centered Möbius bilinear bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 .

import Definitions.hex_5e.hex_71.Def_GRH_LogarithmicMoebius

namespace GRH.LogMoments
open Finset GRH.LogarithmicMoebius
open scoped Classical
noncomputable section

def radius (N : ℕ) : ℝ := Real.sqrt (scale N)

def reduced (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N : ℕ),
    |residue (a : ZMod q) N| * radius N ^ k ≤ C * N

def allClasses (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ),
    |residue a N| * radius N ^ k ≤ C * N

def harmonic (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (U : ℕ),
    |GRH.reducedMoebiusHarmonic q U| * radius U ^ k ≤ C * Real.sqrt q

def divided {q : ℕ} (a : (ZMod q)ˣ) (d : ℕ) : (ZMod q)ˣ :=
  if h : IsUnit (d : ZMod q) then h.unit⁻¹ * a else 1

def coefficient (q : ℕ) [NeZero q] (a : ZMod q) (k n : ℕ) : ℝ :=
  |GRH.centeredMoebiusBilinear q a n| / ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1)) ^ k

def moment (q : ℕ) [NeZero q] (a : ZMod q) (k : ℕ) : ℝ :=
  ⨆ n : ℕ, coefficient q a k n

def halfDisk : Prop :=
  ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
    (∀ k : ℕ, BddAbove (Set.range (coefficient q a k))) ∧
    ∀ t : ℝ, 0 < t → t < 1/2 →
      Summable (fun k : ℕ => moment q a k * t^k / (k.factorial : ℝ))

end
end GRH.LogMoments


