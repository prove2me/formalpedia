-- Prove2me | solution 1 for UpperTheory.Gal.Desc.desc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:25:11.528352+00:00
-- url     : https://prove2.me/submissions/9dc1ed1d-3e04-4a86-a4d4-af9cc4f378eb

import Definitions.hex_24.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_SplitRigidity_SplitRigidAlt
import Definitions.hex_3e.hex_63.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_BcBackOffTOfSat
import Definitions.hex_77.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_20.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnramifiedAtOfIsSplitAt
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfIsCsd
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_16.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BaseChangeDescent_Strong
import Theorems.hex_73.hex_ad.Thm_UpperTheory_Gal_Desc_match_of
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_52.hex_38.Thm_GlobalTheory_ContraPair_dualIsConjBy_one
import Theorems.hex_31.hex_06.Thm_GlobalTheory_DRFil_Adapted_dual
import Theorems.hex_bb.hex_dd.Thm_GlobalTheory_GalOfCusp_compNorm_quadChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_f6.hex_71.Thm_GlobalTheory_SplitUnram_isUnramifiedAt_of_isSplitAt
import Theorems.hex_a0.hex_2b.Thm_PI_PrimeLogOverPWork_u3
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.LFun GlobalTheory.PRep Formalism.UG
open GlobalTheory.GalOfCusp PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange UpperTheory.V.Z.Tf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Desc
namespace UpperTheory.Gal.Desc
theorem _root_.solution (hB : BcSpeh) (h1 : CompUnique) (h3 : OneFactor) (hJ : GlobalTheory.Published.JacquetShalikaBound)
    (hM : GlobalTheory.Published.CuspidalMultiplicityOne) (hR : SR.SplitRigid) (hT : GOne.Thin) (hU : GOne.UnitOf) (hW : WeakAll) :
    GlobalTheory.Cong.Desc := by
  intro E _ _ _ l a _ ha π ⟨hreg, hpol, hg, _⟩
  have hE : GlobalTheory.BCT.Unr E := fun w => by
    by_cases hs : IsSplitAt w
    · exact GlobalTheory.SplitUnram.isUnramifiedAt_of_isSplitAt E w hs
    · exact (hg.2.2 w hs).2.1
  have hd : GlobalTheory.ContraPair.DualIsConj π := by
    have := hpol.dual
    rwa [map_pow, compNorm_quadChar, one_pow, GlobalTheory.ContraPair.dualIsConjBy_one] at this
  obtain ⟨U, u1, u2, u3⟩ := hW E hE a ha π hreg hd fun w hw => (hg.2.2 w hw).2.2
  exact ⟨U, match_of hB h1 h3 hJ hM hR hT hE ha π (hU E a ha π hd) U u1 u2 u3⟩
end UpperTheory.Gal.Desc
