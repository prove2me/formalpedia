-- Prove2me | solution 1 for GlobalTheory.Fc.GoodLinked.row_good_atAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:13:04.444788+00:00
-- url     : https://prove2.me/submissions/c1d59721-791c-412e-914f-d61262c1c5b8

import Mathlib
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_a2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientDutyInPlaceStatement
import Definitions.hex_9c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepresentationComponentStatement
import Definitions.hex_09.hex_23.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TypePrimeFiniteGroupInductionFactor
import Definitions.hex_e3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkedBundlesGoodOfLocalLanglands
import Theorems.hex_67.hex_7e.Thm_GlobalTheory_Fc_GoodLinked_eventually_goodRec
import Theorems.hex_f7.hex_ef.Thm_GlobalTheory_Fc_GoodLinked_row_goodRec
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_24.hex_7a.Thm_GlobalTheory_Fc_LgModel_rowL_of_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.GoodLinked
namespace GlobalTheory.Fc.GoodLinked
theorem _root_.solution : GlobalTheory.GLq.Green → GlobalTheory.Published.ZelevinskyPolynomialRing → GlobalTheory.Published.DepthZeroInertia →
    ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP),
    (∀ K B f T w Z Wt p0 t nch n xd c, N K B f T w Z Wt p0 t nch n xd c →
      Nonempty (GlobalTheory.HeightCounting.Up.NEb hL K B f T w Z Wt p0 t nch n xd c)) →
    RL.At (prmR N S Γ) fun Q L => Row Q L (AtAll fun D _ _ (_ : Bundle _ _ _) => Formalism.BasicNotions.GoodFTAll D) :=
  fun h1 h2 h3 hL N S Γ hN => LgModel.rowL_of_good (eventually_goodRec h1 h2 h3 hL N S Γ hN) (row_goodRec _)
end GlobalTheory.Fc.GoodLinked
