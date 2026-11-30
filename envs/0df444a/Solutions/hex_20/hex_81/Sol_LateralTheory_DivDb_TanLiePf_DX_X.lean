-- Prove2me | solution 1 for LateralTheory.DivDb.TanLiePf.DX_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:10.781709+00:00
-- url     : https://prove2.me/submissions/3aa5f172-f7f1-4b78-b95a-90b9e1ba5cb8

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_eb.hex_ec.Def_Development_EtaleCohomology_DivisorCycles_TanLiePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TanLiePf
open LateralTheory.DivDb
namespace LateralTheory.DivDb.TanLiePf
theorem _root_.solution {C : Type} [Field C] {N : ℕ} (Y : Mat C N) (p : Fin N × Fin N) :
    DX Y (MvPolynomial.X p) = ∑ k, MvPolynomial.C (Y p.1 k) * MvPolynomial.X (k, p.2) := by
  simp [DX, MvPolynomial.mkDerivation_X]
end LateralTheory.DivDb.TanLiePf
