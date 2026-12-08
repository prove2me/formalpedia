-- Prove2me | Definitions.hex_5c.hex_0f.Def_Prove2MeAlexanderssonTransportation
-- name    : Prove2MeAlexanderssonTransportation
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:57:43.305659+00:00
-- url     : https://prove2.me/theorems/5c0ff3fc-86dc-5f1d-be9a-428882a26300
-- title:
--   Nonreal roots of actual transportation Ehrhart numerators — definitions
-- statement:
--   Dilation counts use actual nonnegative integer arrays with the original margins scaled by k. The dimension is 2m. The numerator coefficients are the degree-zero through degree-2m coefficients of the lattice-count series times (1−z)^(2m+1). The root multiset retains multiplicities.
-- source:
--   Per Alexandersson, transportation polytopes with an entry above one in both margin vectors, https://github.com/PerAlexandersson/RealRooted/issues/2627

import Mathlib

namespace Prove2MeAlexanderssonTransportation

def Margins (m k : ℕ) (a : Fin 3 → Fin (m+1) → ℕ) : Prop :=
  (∀ i : Fin 3, (∑ j, a i j)=(if i.val < 2 then k else m*k)) ∧
  (∀ j : Fin (m+1), (∑ i, a i j)=(if j.val=0 then 2*k else k))

noncomputable def dilationCount (m k : ℕ) : ℕ :=
  Set.ncard {a : Fin 3 → Fin (m+1) → ℕ | Margins m k a}

noncomputable def hStar (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (2*m+1),
    Polynomial.C (∑ r ∈ Finset.range (j+1),
      (-1 : ℂ)^r*((2*m+1).choose r : ℂ)*(dilationCount m (j-r) : ℂ)) *
      Polynomial.X^j

noncomputable def nonrealMultiplicity (P : Polynomial ℂ) : ℕ := by
  classical
  exact (P.roots.filter (fun z => z.im ≠ 0)).card

end Prove2MeAlexanderssonTransportation


