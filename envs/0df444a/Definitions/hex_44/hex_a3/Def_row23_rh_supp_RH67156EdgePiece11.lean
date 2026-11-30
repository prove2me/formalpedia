-- Prove2me | Definitions.hex_44.hex_a3.Def_row23_rh_supp_RH67156EdgePiece11
-- name    : row23_rh_supp_RH67156EdgePiece11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:15:22.298513+00:00
-- url     : https://prove2.me/theorems/44a3d84f-9612-4bb9-bd38-479c7ac4a4e2
-- title:
--   Row 23 RH support: RH67156EdgePiece11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_c5.hex_a2.Def_row23_rh_supp_RH67156EdgeCandidate
import Definitions.hex_23.hex_4a.Def_row23_rh_supp_RH67156FastPiece11Prefixes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Edge

/-- The nineteenth contour piece, checked through short evaluator transitions. -/
theorem piece11_checked :
    Arb4.pieceOK proposed.tn proposed.tq proposed.N proposed.L (proposed.pc 11) = true := by
  have h1 : runO (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) (proposed.pc 11).oc
      (proposed.N - 2) (StO.init (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) 5) =
      RH67156FastPiece11.state39 := by
    change runO RH67156FastPiece11.cfg RH67156FastPiece11.oc 19498
      RH67156FastPiece11.state00 = RH67156FastPiece11.state39
    exact RH67156FastPiece11.prefix06
  have h2 : runO (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) (proposed.pc 11).oc 1
      RH67156FastPiece11.state39 = RH67156FastPiece11.state40 := by
    change runO RH67156FastPiece11.cfg RH67156FastPiece11.oc 1
      RH67156FastPiece11.state39 = RH67156FastPiece11.state40
    exact RH67156FastPiece11.transition07
  unfold Arb4.pieceOK
  dsimp only
  rw [h1, h2]
  decide +kernel

end RH67156Edge
#print axioms RH67156Edge.piece11_checked


