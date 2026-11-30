-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LProperPf.LProper_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:50:44.962108+00:00
-- url     : https://prove2.me/submissions/8b49658b-f4c4-4c56-adef-aee786a5ccab

import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_8f.hex_c7.Def_Development_EtaleCohomology_EtaleTrace_LProperPf
import Theorems.hex_8d.hex_67.Thm_LateralTheory_EtaleTrace_LProperPf_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LProperPf
open LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace.LProperPf
theorem _root_.solution : LPdCut.LProper := by
  intro k _ N
  have hi : IsIso (CommRingCat.ofHom (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bij k N)
  unfold PNto
  infer_instance
end LateralTheory.EtaleTrace.LProperPf
