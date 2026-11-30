-- Prove2me | Definitions.hex_11.hex_1c.Def_row23_rh_supp_RH66388EdgePiece04
-- name    : row23_rh_supp_RH66388EdgePiece04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:24:46.494403+00:00
-- url     : https://prove2.me/theorems/111ccd39-2b12-4f89-a5f3-8bb44303ce07
-- title:
--   Row 23 RH support: RH66388EdgePiece04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_af.hex_b1.Def_row23_rh_supp_RH66388EdgeCandidate
import Definitions.hex_44.hex_3d.Def_row23_rh_supp_RH66388FastPiece04Prefixes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Edge

/-- The nineteenth contour piece, checked through short evaluator transitions. -/
theorem piece04_checked :
    Arb4.pieceOK proposed.tn proposed.tq proposed.N proposed.L (proposed.pc 4) = true := by
  have h1 : runO (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) (proposed.pc 4).oc
      (proposed.N - 2) (StO.init (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) 5) =
      RH66388FastPiece04.state39 := by
    change runO RH66388FastPiece04.cfg RH66388FastPiece04.oc 19498
      RH66388FastPiece04.state00 = RH66388FastPiece04.state39
    exact RH66388FastPiece04.prefix06
  have h2 : runO (ArbEcon.OrderK.cfg64 proposed.tn proposed.tq) (proposed.pc 4).oc 1
      RH66388FastPiece04.state39 = RH66388FastPiece04.state40 := by
    change runO RH66388FastPiece04.cfg RH66388FastPiece04.oc 1
      RH66388FastPiece04.state39 = RH66388FastPiece04.state40
    exact RH66388FastPiece04.transition07
  unfold Arb4.pieceOK
  dsimp only
  rw [h1, h2]
  decide +kernel

end RH66388Edge
#print axioms RH66388Edge.piece04_checked


