-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Rat.posH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:43.88448+00:00
-- url     : https://prove2.me/submissions/4305f1dc-dbd3-45a6-b728-5fad9708128b

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_a6.hex_dc.Thm_Formalism_L2_Col_csd_hasRatBasis
import Theorems.hex_ca.hex_55.Thm_Formalism_L2_Col_GSD_posAt_ipAt
import Theorems.hex_1e.hex_f1.Thm_Formalism_L2_Col_GSD_gram_ipAt
import Theorems.hex_ea.hex_81.Thm_Formalism_L2_Col_GFam_toCSDOf_rat
import Theorems.hex_8e.hex_a7.Thm_Formalism_L2_Col_GSD_toCSDOf_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
namespace Formalism.L2.Col.GSD
namespace Rat
theorem _root_.solution {S : GSD K} (R : S.Rat) (h : S.Ok) : S.PosH h := by
  intro v
  rw [← S.gram_ipAt h (csd_hasRatBasis _ (S.toCSDOf_rat h R S.outSec)) v]
  exact S.posAt_ipAt h R.pos (S.hB h) v
end Rat
end Formalism.L2.Col.GSD
