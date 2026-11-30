-- Prove2me | solution 1 for LateralTheory.E.LeafSurj0WPf.LeafSurj0W_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:39:54.721239+00:00
-- url     : https://prove2.me/submissions/60319472-7b6e-48f5-bd8f-41c4c13fc6bd

import Definitions.hex_9f.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_CovOfPoints
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_PointDetect0Of
import Definitions.hex_a8.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
import Definitions.hex_d2.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPtPf
import Definitions.hex_3b.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocSurjPf
import Definitions.hex_e4.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocInjPf
import Definitions.hex_2d.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwAdjPf
import Definitions.hex_e3.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwGenPf
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Definitions.hex_97.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_ResZeroOfRange
import Theorems.hex_83.hex_ee.Thm_LateralTheory_E_LeafSurj0WPf_core
import Theorems.hex_bf.hex_21.Thm_LateralTheory_E_E8_TwSec_Gen_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafSurj0WPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.E8.TwSec
namespace LateralTheory.E.LeafSurj0WPf
theorem _root_.solution : LateralTheory.E.LeafSurj0Pf.LeafSurj0W := by
  intro hy q _ k _ _ i B W Y0 Y1 Y2 _ ι _ V _ p g1 g2 _ _ h2 _ U y x hx
  exact core hy.2.2.2.2.2.2.2.1 q i ι (g2 ≫ g1 ≫ p) U y x hx
end LateralTheory.E.LeafSurj0WPf
