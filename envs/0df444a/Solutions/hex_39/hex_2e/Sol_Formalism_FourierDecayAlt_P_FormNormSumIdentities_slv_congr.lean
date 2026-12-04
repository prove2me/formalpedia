-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.slv_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:51:03.085228+00:00
-- url     : https://prove2.me/submissions/8dffb794-0a4d-4e40-8ce9-4a4e9f11731f

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (T : D.LevTower k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (i : ℕ) (hi : i ≤ r) (w : List C.Letter) {P P' : C.LPt} (e : P = P') (hp : D.ptSize P = i)
    (hp' : D.ptSize P' = i) : KB.slv T F i hi w P hp = KB.slv T F i hi w P' hp' := by
  subst e; rfl
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
