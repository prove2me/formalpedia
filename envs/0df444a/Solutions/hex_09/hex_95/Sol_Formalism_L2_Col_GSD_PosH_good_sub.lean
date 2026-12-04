-- Prove2me | solution 1 for Formalism.L2.Col.GSD.PosH.good_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:11:17.594014+00:00
-- url     : https://prove2.me/submissions/2ffb09a6-b60d-45c7-a39d-4f6ead2f5e3a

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
import Theorems.hex_5f.hex_c6.Thm_Formalism_L2_Col_GSD_PosH_frameOK
import Theorems.hex_09.hex_0d.Thm_Formalism_L2_Col_GSD_PosH_frameOK_sub
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_f6.hex_ac.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_pull_spec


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
variable {S}
variable (S)
variable {S}
namespace Formalism.L2.Col.GSD
namespace PosH
theorem _root_.solution {h : S.Ok} (hp : S.PosH h) {L : Submodule (𝓞 K) S.EqFun} (hL : Submodule.IsLattice K L)
    (U : Submodule K S.EqFun) : (S.subH h U (L.comap (U.subtype.restrictScalars (𝓞 K)))).Good := by
  have h1 := (pull_spec K (S.toH h L) U (Fin (S.subD h U)) (S.subB h U) U.subtype (hp.frameOK L)
    (Submodule.injective_subtype U)).2.2.2.2 (hp.good hL)
  exact ⟨hp.frameOK_sub U _, h1.2.1, h1.2.2⟩
end PosH
end Formalism.L2.Col.GSD
