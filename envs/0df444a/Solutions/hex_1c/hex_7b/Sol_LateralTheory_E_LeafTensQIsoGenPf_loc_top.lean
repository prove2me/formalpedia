-- Prove2me | solution 1 for LateralTheory.E.LeafTensQIsoGenPf.loc_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:39:14.842755+00:00
-- url     : https://prove2.me/submissions/892a1e1e-227f-4f70-ae1d-6c801292812e

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_78.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleComplexAcyclicIffLocalExactness
import Definitions.hex_45.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoGenPf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensQIsoGenPf
namespace LateralTheory.E.LeafTensQIsoGenPf
theorem _root_.solution (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop) (h : ∀ V g, P V g) : Loc U P :=
  ⟨⊤, (Scheme.etaleTopology.{0}).top_mem U, fun V g _ => h V g⟩
end LateralTheory.E.LeafTensQIsoGenPf
