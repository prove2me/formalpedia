-- Prove2me | Definitions.hex_59.hex_73.Def_OptCorrEqEFG_T5K_HBW
-- name    : OptCorrEqEFG_T5K_HBW
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:28:32.104977+00:00
-- url     : https://prove2.me/theorems/59739cef-822e-55ab-9c03-53d2745914ed
-- title:
--   Theorem 5 proof library: wire gadgets well-formed
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the well-formedness of the gadgets of each circuit wire, by case analysis on the gate.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_01.hex_65.Def_OptCorrEqEFG_T5K_HBA
section PK_Sol5_HB_WireG
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
namespace HB
open FixpReciprocal
section
variable (I : BasicData)
set_option maxHeartbeats 2000000 in
theorem wire_GOK (hI : I.circ.WellFormed) (k : ℕ) (hk : k < K I) :
    ∀ g ∈ wireGadgets I k, GOK (npl I) g := by
  have ht := tw_lt I
  unfold wireGadgets
  split_ifs with hkn
  · have hy : Yv I k < tw I := by simp [Yv, tw, Tv, TB]; omega
    simp [-Prod.forall, GOK, aff, Np, Nn, Mp, Mn, blk, npl]
    and_intros <;> omega
  · have hrb := op_reads I hI k hk hkn
    generalize I.circ.ops.getD (k - nI I) (AlgOp.const 0) = op at hrb
    cases op <;> simp [AlgOp.ReadsBelow] at hrb <;>
      simp [-Prod.forall, GOK, aff, prodG, Np, Nn, Mp, Mn, blk, npl] <;> and_intros <;> omega
end
end HB
end OptCorrEqEFG.T5H

end PK_Sol5_HB_WireG


