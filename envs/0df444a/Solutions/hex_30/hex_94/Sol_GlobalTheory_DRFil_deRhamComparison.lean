-- Prove2me | solution 1 for GlobalTheory.DRFil.deRhamComparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:13:39.272832+00:00
-- url     : https://prove2.me/submissions/f4c27f17-0cf0-4e12-881d-ff1f3fc7907a

import Mathlib
import Definitions.hex_bc.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DualExactSequence
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedPowOfUnits
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_be.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndepOfLinearIndependentDdRE
import Definitions.hex_b8.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankMulLeFinrankDdROfSpans
import Definitions.hex_0f.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinBasisSubsetOfIsField
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanDOfFixed
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFilteredStatement
import Definitions.hex_e9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLeStatement
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorBcrisToBdR
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Theorems.hex_3f.hex_55.Thm_GlobalTheory_DRFil_crysDeRhamAt
import Theorems.hex_97.hex_81.Thm_GlobalTheory_DRFil_ddRSpanAt
import Theorems.hex_af.hex_36.Thm_GlobalTheory_DRFil_componentIsoAt
import Theorems.hex_07.hex_23.Thm_GlobalTheory_DRFil_unramOntoAt
import Theorems.hex_3c.hex_07.Thm_GlobalTheory_DRFil_filZeroAt
import Theorems.hex_32.hex_9b.Thm_GlobalTheory_DRFil_strictAt
import Theorems.hex_6c.hex_97.Thm_GlobalTheory_DRFil_dualJumpsAt
import Theorems.hex_73.hex_80.Thm_GlobalTheory_DRFil_tensorJumpsAt
import Theorems.hex_ad.hex_4c.Thm_GlobalTheory_DRFil_twistJumpsAt
import Theorems.hex_63.hex_1b.Thm_GlobalTheory_DRFil_potCrysDeRhamAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DRFil
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI)
include T
open GlobalTheory.IndefiniteRowSideFullHecke.DualExactSequence
variable (K LL : FinExt l)
omit T
namespace GlobalTheory.DRFil
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (h : GlobalTheory.Per.IsStd P AI) : DeRhamComparison l P := by
  obtain ⟨T⟩ := h
  exact ⟨fun K _ LL _ => crysDeRhamAt T K LL, fun K _ LL _ => ddRSpanAt T K LL,
    fun K _ LL _ => componentIsoAt T K LL, fun K _ LL _ => unramOntoAt T K LL,
    fun K _ LL _ => filZeroAt T K LL, fun K _ LL _ => strictAt T K LL, fun K _ LL _ => dualJumpsAt T K LL,
    fun K _ LL _ => tensorJumpsAt T K LL, fun K _ LL _ => twistJumpsAt T K LL,
    fun K _ LL _ => potCrysDeRhamAt T K LL⟩
end GlobalTheory.DRFil
