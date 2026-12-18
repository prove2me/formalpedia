-- Prove2me | Definitions.hex_0f.hex_81.Def_ProperEqExtensive_PPADRed
-- name    : ProperEqExtensive_PPADRed
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T07:55:14.996006+00:00
-- url     : https://prove2.me/theorems/0f8174b0-acdb-546c-926f-d2588774bc25
-- title:
--   Perturbation parameter of the PPAD reduction for proper equilibria
-- statement:
--   For an extensive-form game $\Gamma$ with code $\langle\Gamma\rangle$ of length $s$, the perturbation parameter of the PPAD reduction is
--
--   $$
--   \hat\varepsilon(\Gamma) = 2^{-(s+10)^6}.
--   $$
--
--   It is singly exponentially small in the input size and has a polynomial-size binary code. The reduction computes an exact $\hat\varepsilon$-sequentially proper equilibrium (in the LP (4) convention) as a PPAD fixed point and converts it into an exact normal-form proper equilibrium; the parameter is small enough that the combinatorial type of a vertex of the corresponding polyhedron of $\varepsilon$-equilibria is stable for all $\varepsilon \in (0, \hat\varepsilon]$ (the role of Lemma 5.3 in the paper).
-- source:
--   arXiv:2602.10096v1, Theorem 5.7 (2) and Lemma 5.3, pp. 14-15: the singly exponentially small parameter ε̂ used to find an ε̂-sequentially proper equilibrium

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

/-- The perturbation parameter used by the PPAD reduction for a game `Γ`:
`ε̂(Γ) = 2^{-(|⟨Γ⟩| + 10)^6}`, singly exponentially small in the code length of `Γ`. -/
noncomputable def ppadEps (Γ : EFG) : ℚ := 1 / 2 ^ ((Γ.enc.length + 10) ^ 6)

end ProperEqExtensive.PPADRed


