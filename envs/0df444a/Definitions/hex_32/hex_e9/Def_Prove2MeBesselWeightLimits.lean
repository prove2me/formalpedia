-- Prove2me | Definitions.hex_32.hex_e9.Def_Prove2MeBesselWeightLimits
-- name    : Prove2MeBesselWeightLimits
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:45.29272+00:00
-- url     : https://prove2.me/theorems/32e98c0c-d718-52cd-8372-567cdb1202aa
-- title:
--   López Pouso–Segura’s three Bessel weight-sequence conjectures — definitions
-- statement:
--   The Bessel functions J₀ and J₁ use their entire Taylor series. The increasing sequence enumerates all positive J₀ zeros, at which J₁ is nonzero. Its index zero is the first positive zero. C uses source indexing, while the indices of E and K are shifted back by one.
-- source:
--   López Pouso and Segura, Uniform relations between the Gauss–Legendre nodes and weights, Conjectures 2, 5 and 8, https://doi.org/10.1186/s13660-025-03283-w

import Mathlib

namespace Prove2MeBesselWeightLimits

noncomputable def J0 (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ)^m * (x/2)^(2*m) / (m.factorial : ℝ)^2

noncomputable def J1 (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ)^m * (x/2)^(2*m+1) /
    ((m.factorial : ℝ)*((m+1).factorial : ℝ))

def PositiveZeros (z : ℕ → ℝ) : Prop :=
  StrictMono z ∧ (∀ n, 0 < z n ∧ J0 (z n)=0 ∧ J1 (z n)≠0) ∧
    ∀ x : ℝ, 0 < x → J0 x=0 → ∃ n, z n=x

noncomputable def lambda (z : ℕ → ℝ) (n : ℕ) : ℝ := (z n)^2

noncomputable def a (z : ℕ → ℝ) (n : ℕ) : ℝ := ((J1 (z n))⁻¹)^2

noncomputable def S (z : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, a z j

noncomputable def T (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, lambda z j * a z j

noncomputable def C (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  2*S z i + a z i - lambda z i/2

noncomputable def E (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  2*S z (i+1) - (lambda z i+lambda z (i+1))/4

noncomputable def K (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  S z (i+1) - T z (i+1)/(2*S z (i+1))

end Prove2MeBesselWeightLimits


