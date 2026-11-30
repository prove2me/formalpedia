-- Prove2me | Definitions.hex_91.hex_1d.Def_row23_rh_supp_RH67156EdgePiece35
-- name    : row23_rh_supp_RH67156EdgePiece35
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:44:57.381812+00:00
-- url     : https://prove2.me/theorems/911d43f8-7988-4bcb-b3f0-86b11a2930d6
-- title:
--   Row 23 RH support: RH67156EdgePiece35
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_c5.hex_a2.Def_row23_rh_supp_RH67156EdgeCandidate
import Definitions.hex_e9.hex_01.Def_row23_rh_supp_RH67156FastPiece35Prefixes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Edge

/-- The nineteenth contour piece, checked through short evaluator transitions. -/
theorem piece35_checked :
    Arb4.pieceOK proposed.tn proposed.tq proposed.N proposed.L (proposed.pc 35) = true := by
  have h1 : runO (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) (proposed.pc 35).oc
      (proposed.N - 2) (StO.init (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) 5) =
      RH67156FastPiece35.state39 := by
    change runO RH67156FastPiece35.cfg RH67156FastPiece35.oc 19498
      RH67156FastPiece35.state00 = RH67156FastPiece35.state39
    exact RH67156FastPiece35.prefix06
  have h2 : runO (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) (proposed.pc 35).oc 1
      RH67156FastPiece35.state39 = RH67156FastPiece35.state40 := by
    change runO RH67156FastPiece35.cfg RH67156FastPiece35.oc 1
      RH67156FastPiece35.state39 = RH67156FastPiece35.state40
    exact RH67156FastPiece35.transition07
  unfold Arb4.pieceOK
  dsimp only
  rw [h1, h2]
  decide +kernel

end RH67156Edge
#print axioms RH67156Edge.piece35_checked


