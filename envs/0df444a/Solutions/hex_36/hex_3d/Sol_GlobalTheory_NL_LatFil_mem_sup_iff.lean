-- Prove2me | solution 1 for GlobalTheory.NL.LatFil.mem_sup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:30:02.688031+00:00
-- url     : https://prove2.me/submissions/b5858a32-5ac5-4e14-85c1-f0f2288c7c7e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltrationStatement
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLatticeStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Theorems.hex_f7.hex_1f.Thm_GlobalTheory_NL_LatFil_crd_sup
import Theorems.hex_92.hex_ab.Thm_GlobalTheory_NL_LatFil_sum_tmul_mem_filV
import Theorems.hex_e0.hex_a1.Thm_GlobalTheory_NL_LatFil_sub_sum_mem_compKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LatFil
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O) (ι : LL →ₐ[Qp] BdR)
variable {n : ℕ} (bV : Module.Basis (Fin n) LL T.V)
namespace GlobalTheory.NL.LatFil
theorem _root_.solution (hι : ∀ c, ι c ∈ PD.Fil 0) (a : ℤ) (z : T.V ⊗[Qp] BdR) :
    z ∈ compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) a ↔ ∀ α, crd T ι (bV.coord α) z ∈ PD.Fil a :=
  ⟨fun hz _ => crd_sup PD T ι hι _ a hz, fun hz => Submodule.mem_sup.2
    ⟨_, sub_sum_mem_compKer T ι bV z, _, sum_tmul_mem_filV PD T bV a _ hz, sub_add_cancel _ _⟩⟩
end GlobalTheory.NL.LatFil
