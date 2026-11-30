-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.qcqs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:34.826511+00:00
-- url     : https://prove2.me/submissions/71f5ef4d-e48b-4d34-8419-22c5e2b855a3

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
theorem _root_.solution {A : Type} [CommRing A] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) [QuasiCompact p] [QuasiSeparated p] :
    CompactSpace X ∧ QuasiSeparatedSpace X :=
  ⟨QuasiCompact.compactSpace_of_compactSpace p, quasiSeparatedSpace_of_quasiSeparated p⟩
end LateralTheory.E.t_E2Cut
