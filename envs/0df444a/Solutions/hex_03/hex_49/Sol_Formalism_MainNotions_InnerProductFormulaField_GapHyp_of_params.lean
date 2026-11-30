-- Prove2me | solution 1 for Formalism.MainNotions.InnerProductFormulaField.GapHyp_of_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:57:47.700458+00:00
-- url     : https://prove2.me/submissions/30e232f4-1e86-4a64-9ebf-02ae9a96d4c3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InnerProductFormulaField
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Finset MeasureTheory
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.InnerProductFormulaField
theorem _root_.solution {D : D7} (T : ThetaX D) {L : SizeData₂ D} (P : ParameterChoice' D L) : GapHyp T := by
  intro τ j h
  have h1 := (P.nodes_gap τ j h).1
  have h2 := P.heightBound_ge_rank_cubic
  have hb : (Formalism.MainNotions.ZetaProductPairs.parD T).b τ = (D.hc τ).b := D.hcW_b _ _
  rw [hb]
  have h3 : (Nfun D : ℝ) = (D.R.k : ℝ) + D.R.m * (D.R.t + (D.R.r + 6) + 1) := by
    unfold Nfun; push_cast; ring
  rw [h3]
  linarith
end Formalism.MainNotions.InnerProductFormulaField
