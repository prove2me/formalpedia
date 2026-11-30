-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.primalState_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:54:21.522401+00:00
-- url     : https://prove2.me/submissions/e7b8ff39-c41b-4c06-b93f-1061ff0fc645

import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    primalState p n oracle (k + 1) =
      let old := primalState p n oracle k
      let sNext := old.s - increment n k • oracle.gradient old.x
      let vNext := belowMirrorMap p sNext
      let xNext :=
        (weight n k / weight n (k + 1)) • old.x +
        (increment n (k + 1) / weight n (k + 1)) • vNext +
        (increment n k / weight n (k + 1)) • (vNext - old.v)
      ⟨sNext, vNext, xNext⟩ := rfl
end V7.Stage3BelowTwoS3F
