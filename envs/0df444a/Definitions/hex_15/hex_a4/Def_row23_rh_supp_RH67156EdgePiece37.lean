-- Prove2me | Definitions.hex_15.hex_a4.Def_row23_rh_supp_RH67156EdgePiece37
-- name    : row23_rh_supp_RH67156EdgePiece37
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:48:02.067531+00:00
-- url     : https://prove2.me/theorems/15a42de6-1a86-4e57-aabc-d59944c95761
-- title:
--   Row 23 RH support: RH67156EdgePiece37
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_c5.hex_a2.Def_row23_rh_supp_RH67156EdgeCandidate
import Definitions.hex_46.hex_d4.Def_row23_rh_supp_RH67156FastPiece37Prefixes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Edge

/-- The nineteenth contour piece, checked through short evaluator transitions. -/
theorem piece37_checked :
    Arb4.pieceOK proposed.tn proposed.tq proposed.N proposed.L (proposed.pc 37) = true := by
  have h1 : runO (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) (proposed.pc 37).oc
      (proposed.N - 2) (StO.init (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) 5) =
      RH67156FastPiece37.state39 := by
    change runO RH67156FastPiece37.cfg RH67156FastPiece37.oc 19498
      RH67156FastPiece37.state00 = RH67156FastPiece37.state39
    exact RH67156FastPiece37.prefix06
  have h2 : runO (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) (proposed.pc 37).oc 1
      RH67156FastPiece37.state39 = RH67156FastPiece37.state40 := by
    change runO RH67156FastPiece37.cfg RH67156FastPiece37.oc 1
      RH67156FastPiece37.state39 = RH67156FastPiece37.state40
    exact RH67156FastPiece37.transition07
  unfold Arb4.pieceOK
  dsimp only
  rw [h1, h2]
  decide +kernel

end RH67156Edge
#print axioms RH67156Edge.piece37_checked


