-- Prove2me | Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
-- name    : APSCounting893_Main_DegreeInitialSets
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T02:06:36.652392+00:00
-- url     : https://prove2.me/theorems/51b4a1d2-43e4-5849-a27f-58ba35b56309
-- title:
--   Cumulative-degree initial root sets
-- statement:
--   Let $d_0,d_1,\ldots$ be nonnegative integers. Define the cumulative offsets and rational initial sets by
--   $$e_i=\sum_{j<i}d_j,\qquad A_i=\{e_i+1,\ldots,e_i+d_i\}\subset\mathbb Q.$$
--   The set $A_i$ is represented as the image of the finite index type $\{0,\ldots,d_i-1\}$ under $k\mapsto e_i+k+1$; it is empty when $d_i=0$.
--
--   These are the degree blocks used to choose the disjoint initial linear factors in the homotopy resultant construction. Their cumulative offsets and selected integer roots are computed by the accompanying uniform degree metadata machines.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Section 5.1, the offsets e_i defined immediately before Lemma 5.2, printed p. 33 (PDF p. 35), and their use in Lemma 5.4, printed pp. 34–35 (PDF pp. 36–37). https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Rat.Cast.Defs
set_option autoImplicit false
namespace APSCounting893.Main
/-- The cumulative degree offset preceding the i-th initial factor block. -/
def degreeOffset (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j∈Finset.range i,d j
/-- The consecutive rational initial roots indexed by the i-th degree block. -/
def degreeInitialSet (d : ℕ → ℕ) (i : ℕ) : Finset ℚ :=
  Finset.univ.image (fun k : Fin (d i)=>((degreeOffset d i+k.val+1 : ℕ) : ℚ))
end APSCounting893.Main


