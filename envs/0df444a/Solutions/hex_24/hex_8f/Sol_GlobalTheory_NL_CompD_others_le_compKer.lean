-- Prove2me | solution 1 for GlobalTheory.NL.CompD.others_le_compKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:10:44.321271+00:00
-- url     : https://prove2.me/submissions/51de725a-8415-45e6-a693-453372262861

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_0c.hex_5d.Thm_GlobalTheory_NL_CompD_mem_DdRE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_33.Thm_GlobalTheory_DRFil_mem_DdRE
import Theorems.hex_bd.hex_57.Thm_GlobalTheory_DeRhamCompare_mem_DdRE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
namespace GlobalTheory.NL.CompD
theorem _root_.solution (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR)
    (hι : ∀ c, ι (τ c) = algebraMap K BdR c) : others PD T τ ≤ compKer T ι := by
  refine iSup₂_le fun τ' hτ' y hy => ?_
  obtain ⟨c, hc⟩ : ∃ c, τ c - τ' c ≠ 0 := by
    by_contra h
    push Not at h
    exact hτ' (AlgHom.ext fun c => (sub_eq_zero.1 (h c)).symm)
  rw [← Submodule.smul_mem_iff _ hc, sub_smul, ← ((mem_DdRE PD T τ' y).1 hy).2 c, ← hι]
  exact Submodule.subset_span ⟨τ c, y, rfl⟩
end GlobalTheory.NL.CompD
