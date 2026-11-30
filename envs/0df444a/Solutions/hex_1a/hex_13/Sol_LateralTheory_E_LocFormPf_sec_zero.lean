-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.sec_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:25.622164+00:00
-- url     : https://prove2.me/submissions/3334ea18-0e97-4548-807b-7e1dcc2ab540

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution (q : ℕ) (i : ℤ) (V : Scheme.{0}) : ofRings.sec (twF q i) V 0 = 0 := by
  unfold ofRings.sec; exact map_zero _
end LateralTheory.E.LocFormPf
