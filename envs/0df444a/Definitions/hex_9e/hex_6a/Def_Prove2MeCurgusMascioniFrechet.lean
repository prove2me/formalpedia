-- Prove2me | Definitions.hex_9e.hex_6a.Def_Prove2MeCurgusMascioniFrechet
-- name    : Prove2MeCurgusMascioniFrechet
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:17:45.429829+00:00
-- url     : https://prove2.me/theorems/9e6a12ba-1e00-57e4-a830-cd9bcd4742d1
-- title:
--   Extremizers for differential perturbations of complex polynomial roots — definitions
-- statement:
--   The operator is the sum of constant multiples of the iterated formal derivative. Match the two root multisets including every multiplicity by choosing simultaneous labels. For each match take the largest distance, then minimize over all matches. The diameter uses all pairs of roots of the input polynomial.
-- source:
--   Ćurgus and Mascioni, Perturbations of roots under linear transformations of polynomials, §8 and Example 12.3, https://arxiv.org/abs/math/0502027

import Mathlib

namespace Prove2MeCurgusMascioniFrechet

open Polynomial
open scoped BigOperators

noncomputable def differential {n : ℕ} (a : Fin (n+1) → ℂ)
    (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j, C (a j) * (derivative^[j.val]) f

noncomputable def bottleneck (f g : Polynomial ℂ) : ℝ :=
  sInf {r : ℝ | ∃ u v : Fin f.natDegree → ℂ,
    (List.ofFn u : Multiset ℂ)=f.roots ∧
    (List.ofFn v : Multiset ℂ)=g.roots ∧
    r=sSup (Set.range fun i => ‖u i-v i‖)}

noncomputable def maxShift (T : Polynomial ℂ → Polynomial ℂ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ f : Polynomial ℂ,
    0 < f.natDegree ∧ f.natDegree ≤ n ∧ r=bottleneck f (T f)}

noncomputable def diameter (f : Polynomial ℂ) : ℝ :=
  sSup {d : ℝ | ∃ u ∈ f.roots, ∃ v ∈ f.roots, d=‖u-v‖}

end Prove2MeCurgusMascioniFrechet


