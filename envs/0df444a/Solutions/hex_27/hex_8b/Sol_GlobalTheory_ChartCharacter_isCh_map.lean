-- Prove2me | solution 1 for GlobalTheory.ChartCharacter.isCh_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:19.772991+00:00
-- url     : https://prove2.me/submissions/f5ac54f3-ab04-4a8e-a0eb-0a2262629719

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_2a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLeadingMinorsGeOfLeRank
import Definitions.hex_03.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNnrealValuationOfAddValuation
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotIsUnitNatCastOfIsLocalHom
import Definitions.hex_18.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsUniversalChartOfFormalGroupChart
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvSelfTwo
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
import Theorems.hex_7f.hex_b9.Thm_GlobalTheory_ChartCharacter_cz_pt
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_96.hex_35.Thm_GlobalTheory_JetSer_IntTrans_map_ev
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_MultiplicativeSeries_ev_self_two
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_d4.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_nil
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_32.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_map_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartCharacter
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.LogPf
variable {V O F Λ L : Type} [CommRing V] [CommRing O] [CommRing F] [Algebra ℚ F] [Algebra V F] [Algebra O F]
  [CommRing Λ] [StarRing Λ] {d : ℕ}
namespace GlobalTheory.ChartCharacter
theorem _root_.solution (f : V →+* O) (hf : ∀ r, algebraMap O F (f r) = algebraMap V F r) (B : FB V d Λ) {u : PS O 1 d}
    (hu : IsCh (B.G.mapF f) u) : IsCh (B.FK F) (MvPowerSeries.map (algebraMap O F) u) := by
  refine ⟨by rw [constantCoeff_map, hu.1, map_one], ?_⟩
  have h := congrArg (MvPowerSeries.map (algebraMap O F)) hu.2
  have a1 : addOf (B.G.mapF f) (pt O (n := 2) d 0) (pt O d 1) = B.G.mapF f :=
    funext fun j => MultiplicativeSeries.ev_self_two _
  have a2 : addOf (B.FK F) (pt F (n := 2) d 0) (pt F d 1) = B.FK F :=
    funext fun j => MultiplicativeSeries.ev_self_two _
  have cz : CZ (![B.G.mapF f] : Fin 1 → Pt O 2 d) := CZ.cons (fun i => by
    show constantCoeff (MvPowerSeries.map f _) = 0
    rw [constantCoeff_map, B.G.const, map_zero]) CZ.nil
  rw [a1, map_mul, WickVanishing.Nab.map_ev _ cz, WickVanishing.Nab.map_ev _ (cz_pt 0), WickVanishing.Nab.map_ev _ (cz_pt 1)] at h
  rw [a2]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    funext j i
    fin_cases j
    ext mo
    exact (hf _).symm
  · congr 2
    · funext j i
      fin_cases j
      exact WickVanishing.Nab.map_pt F 0 i
    · funext j i
      fin_cases j
      exact WickVanishing.Nab.map_pt F 1 i
end GlobalTheory.ChartCharacter
