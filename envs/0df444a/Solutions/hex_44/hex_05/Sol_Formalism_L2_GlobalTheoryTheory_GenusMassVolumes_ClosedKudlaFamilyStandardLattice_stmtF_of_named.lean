-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice.stmtF_of_named
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:29.381094+00:00
-- url     : https://prove2.me/submissions/0987c641-aff4-4714-961f-5d757ea9fcb4

import Definitions.hex_09.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_ConcTop
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
import Theorems.hex_54.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClosedKudlaFamilyStandardLattice_landherrHasse_of_sig
import Theorems.hex_02.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClosedKudlaFamilyStandardLattice_classItemsAt_all
import Theorems.hex_b4.hex_b7.Thm_Formalism_HermitianLattices_SiegelMassBounds_siegel_mass_ratio
import Theorems.hex_ad.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_class_number_finite
import Theorems.hex_28.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_landherrSmall_of_hasse
import Theorems.hex_cf.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_levels_pro_g
import Theorems.hex_aa.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_siegel_weil_part_one_of_weil_theorem
import Theorems.hex_88.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_theorem_three_all_unitary
import Theorems.hex_c3.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_theorem_two_of_landherr
import Theorems.hex_43.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_class_items
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f4.hex_25.Thm_Formalism_MainNotions_ShortIntervalPrimes_stmtF_of_open
import Theorems.hex_74.hex_f8.Thm_Formalism_MainNotions_StandardLattice_standardMassRatio_of_modelMassRatio
import Theorems.hex_ad.hex_34.Thm_Formalism_MainNotions_StandardLattice_stmtF_of_open
import Theorems.hex_4c.hex_ff.Thm_Formalism_MainNotions_flipTwoThree_stmtF_of_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.ConcTop
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C3 : ℝ) (hC3 : 1 ≤ C3)
    (hR : ∀ x (i : Fm.Ix x), Formalism.L2.Theta.RealTied (Fm.D x i))
    (hW : WeilSiegelCM)
    (hV : ∀ x (i : Fm.Ix x), VolSigIndep (Fm.D x i))
    (hM : ∀ x (i : Fm.Ix x), ClassMass (Fm.D x i))
    (hHC : ∀ x (i : Fm.Ix x), HCFormalDegree (Fm.D x i))
    (hL : ∀ x (i : Fm.Ix x), LandherrSig (Fm.D x i))
    (hG : ∀ x (i : Fm.Ix x), GenusMassStd (Fm.D x i))
    (hN : FamilyMassVolumeBounds Fm → FamilyLevelConditionAdmitted Fm → ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ClassNumberFormula₂ (Fm.D x i) (Fm.ex x hx i).lev) :
    KudlaFamilyStatement Fm C3 :=
  stmtF_of_open Fm C3 (by linarith) (siegel_weil_part_one_of_weil_theorem eps Fm hW)
    (fun _ => standardMassRatio_of_modelMassRatio Formalism.HermitianLattices.SiegelMassBounds.siegel_mass_ratio)
    (fun _ hT x i => ⟨theorem_two_of_landherr (Fm.D x i) (hT x i) (hV x i) (hL x i)
        (fun n _ => classItemsAt_all (Fm.D x i) (hG x i) (hM x i) n),
      volume_mass_of_class_items (Fm.D x i) (hT x i) (hG x i) (class_number_finite (Fm.D x i)) (hM x i)⟩)
    (fun hA x i => theorem_three_all_unitary (Fm.D x i) C3 hC3 (hR x i).cdScale (hHC x i) (hA x i).2.2)
    (fun x hx i => levels_pro_g (Fm.D x i) (Fm.ex x hx i).lev)
    hN
    (fun x i => Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.landherrSmall_of_hasse (Fm.D x i) (landherrHasse_of_sig (Fm.D x i) (hL x i)))
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
