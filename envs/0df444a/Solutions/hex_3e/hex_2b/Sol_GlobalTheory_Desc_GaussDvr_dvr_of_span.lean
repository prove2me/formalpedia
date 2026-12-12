-- Prove2me | solution 1 for GlobalTheory.Desc.GaussDvr.dvr_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:23:41.573127+00:00
-- url     : https://prove2.me/submissions/1fd3ec98-52ae-468b-a65f-7ff41666e55c

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
import Definitions.hex_87.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertySemiAbelianFlatBaseChangeDvrStatement
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVertOfMem
import Definitions.hex_03.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEmbeddings
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtHeightOneVerticalPoint
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussDvr
namespace GlobalTheory.Desc.GaussDvr
theorem _root_.solution {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsLocalRing T] {t : T} (ht : t ≠ 0)
    (h : maximalIdeal T = Ideal.span {t}) : IsDiscreteValuationRing T := by
  have hf : ¬ IsField T := by
    rw [isField_iff_maximalIdeal_eq, h, Ideal.span_singleton_eq_bot]; exact ht
  have h2 : Submodule.IsPrincipal (maximalIdeal T) := ⟨t, h⟩
  exact ((IsDiscreteValuationRing.TFAE T hf).out 0 4).2 h2
end GlobalTheory.Desc.GaussDvr
