-- Prove2me | solution 1 for PositivityTheory.RgUd.bern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:09:47.086493+00:00
-- url     : https://prove2.me/submissions/e5ff7dd0-fa6e-464f-bf84-614207c5ddeb

import Definitions.hex_c4.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_LocStep
import Definitions.hex_65.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_ThmA
import Definitions.hex_98.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerivPos
import Definitions.hex_d5.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_BernOf
import Definitions.hex_b4.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_HighestDerivativeProducts_HighestDerivProd
import Definitions.hex_2d.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ThmBChar0
import Theorems.hex_74.hex_1b.Thm_PositivityTheory_RgUd_thmB_char0
import Theorems.hex_39.hex_e5.Thm_GlobalTheory_RgGu_Leib_Hand_leibnizOrd
import Theorems.hex_34.hex_12.Thm_PositivityTheory_RgUd_Form_U_Final_derivPos
import Theorems.hex_05.hex_01.Thm_PositivityTheory_RgUd_Form_U_Final_derivTop
import Theorems.hex_ae.hex_7b.Thm_PositivityTheory_RgUd_Prod_Final_bern_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
namespace PositivityTheory.RgUd
theorem _root_.solution : BernAt k :=
  Prod.Final.bern_of k (Form.U.Final.derivTop k (thmB_char0 k)) (Form.U.Final.derivPos k (thmB_char0 k))
    (GlobalTheory.RgGu.Leib.Hand.leibnizOrd k)
end PositivityTheory.RgUd
