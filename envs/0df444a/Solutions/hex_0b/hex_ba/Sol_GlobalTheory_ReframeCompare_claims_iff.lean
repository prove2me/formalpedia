-- Prove2me | solution 1 for GlobalTheory.ReframeCompare.claims_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:13:54.413432+00:00
-- url     : https://prove2.me/submissions/c752b618-bc20-4ff8-a850-7cebb631bc35

import Mathlib
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRing
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
import Theorems.hex_16.hex_c4.Thm_GlobalTheory_ReframeCompare_reFrame_iff_integral
import Theorems.hex_62.hex_16.Thm_GlobalTheory_ReframeCompare_genRatio
import Theorems.hex_32.hex_22.Thm_GlobalTheory_ReframeCompare_intFrameGL_iff
import Theorems.hex_09.hex_43.Thm_GlobalTheory_ReframeCompare_xoNumPt_iff_framed
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_ReframeClauses_frBaseChg_iff
import Theorems.hex_36.hex_27.Thm_GlobalTheory_ReframeClauses_reFrame_iff
import Theorems.hex_ab.hex_80.Thm_GlobalTheory_ReframeClauses_tanLin_iff
import Theorems.hex_a9.hex_74.Thm_GlobalTheory_ReframeClauses_xoNumPt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.ReframeCompare
theorem _root_.solution : Claims Xo c ↔
    FrBaseChg Xo c ∧ ReFrame Xo c ∧ XoNumPt Xo c ∧ TanLin Xo ∧ IntDiagUnit Xo c ∧ CombLinear := by
  have h1 := frBaseChg_iff Xo c
  have h2 := reFrame_iff Xo c
  have h3 := reFrame_iff_integral Xo c
  have h4 := xoNumPt_iff Xo c
  have h5 := xoNumPt_iff_framed Xo c
  have h6 := tanLin_iff Xo c
  have h7 := intFrameGL_iff Xo c
  have h8 := genRatio Xo c
  unfold Claims
  tauto
end GlobalTheory.ReframeCompare
