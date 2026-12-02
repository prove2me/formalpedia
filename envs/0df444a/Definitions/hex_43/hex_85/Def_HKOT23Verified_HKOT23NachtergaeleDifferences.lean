-- Prove2me | Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
-- name    : HKOT23Verified_HKOT23NachtergaeleDifferences
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:55.662151+00:00
-- url     : https://prove2.me/theorems/4385f429-8adf-5af1-a6b8-5d807f51541b
-- statement:
--   Let $E$ be a complex normed space and let $G_n:E\to E$ be a sequence of continuous complex-linear operators. Define
--   $$D_n=G_n-G_{n+1},\qquad n\in\mathbb N.$$
--
--   This is the operator difference used for the martingale decomposition of nested ground-space projections. The definition accepts any sequence of operators; projection, nesting, and orthogonality properties must be supplied by separate hypotheses or theorems.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23NachtergaeleDifferences.lean, lines 7–9 (source module Solutions.HKOT23NachtergaeleDifferences). BHH16, https://arxiv.org/pdf/1208.0692v4, Nachtergaele martingale criterion and ground-space differences; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
section
set_option autoImplicit false

namespace HKOT23.BHH

noncomputable def groundSpaceDifference {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (G : ℕ → E →L[ℂ] E) (n : ℕ) : E →L[ℂ] E :=
  G n-G (n+1)







end HKOT23.BHH

end


