-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Rat.maj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:20:29.827762+00:00
-- url     : https://prove2.me/submissions/87521f0e-401b-40a7-95f6-29f16fce10ea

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
import Theorems.hex_dd.hex_62.Thm_Formalism_L2_Col_GSD_PosH_met
import Theorems.hex_a6.hex_dc.Thm_Formalism_L2_Col_csd_hasRatBasis
import Theorems.hex_23.hex_d1.Thm_Formalism_L2_Col_GSD_isSesq_ipAt
import Theorems.hex_1e.hex_f1.Thm_Formalism_L2_Col_GSD_gram_ipAt
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_ea.hex_81.Thm_Formalism_L2_Col_GFam_toCSDOf_rat
import Theorems.hex_8e.hex_a7.Thm_Formalism_L2_Col_GSD_toCSDOf_rat
import Theorems.hex_44.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_sesq_eq_sum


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
theorem _root_.solution {S : GSD K} (R : S.Rat) (h : S.Ok) (v : InfinitePlace K) (φ ψ : S.EqFun) :
    majAt (S.hB h) (stdFrame (S.hGram h)) v φ ψ = S.ipAt h v φ ψ := by
  rw [sesq_eq_sum (isSesq_maj (S.hB h) (stdFrame (S.hGram h))) (S.hB h) v φ ψ,
    sesq_eq_sum (S.isSesq_ipAt h) (S.hB h) v φ ψ, gramOf_maj,
    S.gram_ipAt h (csd_hasRatBasis _ (S.toCSDOf_rat h R S.outSec)) v]
  have := (R.posH h).met v
  unfold metOf at this
  rw [this]
end Rat
end Formalism.L2.Col.GSD
