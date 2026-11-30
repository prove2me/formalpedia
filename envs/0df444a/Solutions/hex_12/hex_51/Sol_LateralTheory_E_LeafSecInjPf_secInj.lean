-- Prove2me | solution 1 for LateralTheory.E.LeafSecInjPf.secInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:01:07.176357+00:00
-- url     : https://prove2.me/submissions/887ddf11-395a-437f-bff8-4fcbeee2dd85

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_ec.hex_fc.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecInjPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSecInjPf
universe u v w
namespace LateralTheory.E.LeafSecInjPf
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (hF : Injective F) (U : Scheme.{0}) :
    Injective ((sheafToPresheaf Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R)) ⋙
      (evaluation _ _).obj (op U)).obj F) :=
  ((evaluationAdjunctionRight (ModuleCat.{1} (ULift.{1} R)) (op U)).comp
    (sheafificationAdjunction Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R)))).map_injective _ hF
end LateralTheory.E.LeafSecInjPf
