-- Prove2me | solution 1 for LateralTheory.E.LocSlicePf.InjOver_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:47:27.91937+00:00
-- url     : https://prove2.me/submissions/82a0f60a-4dd7-4a69-bef9-c1508e91468e

import Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices
import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSlicePf
namespace LateralTheory.E.LocSlicePf
theorem _root_.solution (hM : PullMono) : InjOver := by
  intro R _ X
  have := hM R X
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((Over.forget X).sheafAdjunctionContinuous (ModuleCat.{1} (ULift.{1} R)) (Scheme.etaleTopology.{0}.over X)
      Scheme.etaleTopology.{0})
end LateralTheory.E.LocSlicePf
