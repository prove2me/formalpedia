-- Prove2me | Definitions.hex_07.hex_0f.Def_Prove2MeLipschitzClustering
-- name    : Prove2MeLipschitzClustering
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:52:01.054847+00:00
-- url     : https://prove2.me/theorems/070fe9d2-40ac-5b9a-a100-1ab4b7a93aea
-- title:
--   Kovalev’s linear Lipschitz clustering bounds — definitions
-- statement:
--   A finite cluster at cardinality bound n is a nonempty finite set with at most n distinct points.
-- source:
--   Leonid V. Kovalev, Lipschitz clustering in normed spaces and barycentric spaces, Questions 6.5 and 6.6, https://arxiv.org/html/2610.31555v1#S6

import Mathlib

namespace Prove2MeLipschitzClustering

abbrev FiniteCluster (E : Type*) (n : ℕ) := {A : Finset E // A.Nonempty ∧ A.card ≤ n}

end Prove2MeLipschitzClustering


