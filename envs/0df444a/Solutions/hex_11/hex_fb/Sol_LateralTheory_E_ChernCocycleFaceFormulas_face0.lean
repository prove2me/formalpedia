-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleFaceFormulas.face0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:00:35.050964+00:00
-- url     : https://prove2.me/submissions/f084e530-a028-40ca-bc1c-f0cc41a46e39

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
import Theorems.hex_e1.hex_ae.Thm_P2M_LateralTheory_E_ChernCocycleFaceFormulas__0_eq_9a9516f37190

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
theorem _root_.solution {E : Spc} {U : Scheme.{0}} (x : Sx E 2 U) : x.face 0 = x.sub 1 1 (by omega) := by
  unfold Sx.face Sx.sub SimplicialObject.δ; rw [δ0_eq]
end LateralTheory.E.ChernCocycleFaceFormulas
