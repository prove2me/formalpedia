-- Prove2me | solution 1 for GlobalTheory.BigRec.firstMin_fn_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:17:25.01417+00:00
-- url     : https://prove2.me/submissions/f8ab4297-ffce-4dc8-88d8-c0f35ba6fa73

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_ae.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExpLeOfNegLogSqrtLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.BigRec
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) (th : ℝ) (x : ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) :
    0 ≤ ReciprocityTheory.ChartRestriction.G.I2.phiFD X th x := by
  unfold ReciprocityTheory.ChartRestriction.G.I2.phiFD
  split_ifs <;> positivity
end GlobalTheory.BigRec
