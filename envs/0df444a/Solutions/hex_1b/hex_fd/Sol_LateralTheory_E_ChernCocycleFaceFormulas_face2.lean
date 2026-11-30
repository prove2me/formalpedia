-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleFaceFormulas.face2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:59:30.270539+00:00
-- url     : https://prove2.me/submissions/991911e4-9efb-449c-8f87-b97357a281fb

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
import Theorems.hex_da.hex_74.Thm_P2M_LateralTheory_E_ChernCocycleFaceFormulas__2_eq_0c83139a78ce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas
namespace LateralTheory.E.ChernCocycleFaceFormulas
theorem _root_.solution {E : Spc} {U : Scheme.{0}} (x : Sx E 2 U) : x.face 2 = x.sub 0 1 (by omega) := by
  unfold Sx.face Sx.sub SimplicialObject.δ; rw [δ2_eq]
end LateralTheory.E.ChernCocycleFaceFormulas
