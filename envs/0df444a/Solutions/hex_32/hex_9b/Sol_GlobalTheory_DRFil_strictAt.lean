-- Prove2me | solution 1 for GlobalTheory.DRFil.strictAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:48:08.536994+00:00
-- url     : https://prove2.me/submissions/376f78f3-0406-4bef-8cc3-afb7da0ff02f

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
import Theorems.hex_dd.hex_f3.Thm_GlobalTheory_DRFil_exists_adapted_of_surjective
import Theorems.hex_55.hex_22.Thm_GlobalTheory_DRFil_isField_dR
import Theorems.hex_2e.hex_58.Thm_GlobalTheory_DRFil_filSpans
import Theorems.hex_52.hex_de.Thm_GlobalTheory_DRFil_ext_exact
import Theorems.hex_64.hex_8d.Thm_GlobalTheory_DRFil_ext_injective
import Theorems.hex_8c.hex_d2.Thm_GlobalTheory_DRFil_ext_mem_FildR
import Theorems.hex_d2.hex_0a.Thm_GlobalTheory_DRFil_mem_FildR_of_ext
import Theorems.hex_a1.hex_e2.Thm_GlobalTheory_T_concretePeriod_deRham_module_finrank_le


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
namespace GlobalTheory.DRFil
theorem _root_.solution : StrictAt P K LL := by
  rintro L₀ L₁ L₂ f g ⟨hf, hg, hi, hex, hs⟩ - h₁ - τ a
  have := K.2
  have := LL.2
  have := (GlobalTheory.T.concretePeriod_deRham_module_finrank_le l P AI T K LL L₂.V L₂.ρ).1
  refine ⟨fun x _ hx => ext_injective f hi (hx.trans (map_zero _).symm), fun y => ⟨?_, ?_⟩, fun z => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨ext_mem_FildR _ _ _ f hf τ hx, (ext_exact f g hex hs _).2 ⟨x, rfl⟩⟩
  · rintro ⟨hy, h0⟩
    obtain ⟨x, rfl⟩ := (ext_exact f g hex hs y).1 h0
    exact ⟨x, mem_FildR_of_ext _ _ _ f hf hi τ hy, rfl⟩
  · rw [← (exists_adapted_of_surjective (P.PD K) (isField_dR T) L₁.ρ L₂.ρ g hg hs
      (filSpans T K LL L₁.ρ h₁) τ).2 a]
    rfl
end GlobalTheory.DRFil
