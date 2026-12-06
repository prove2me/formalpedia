-- Prove2me | solution 2 for GlobalTheory.ExpImage.levSum_mem_Ks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:23.034071+00:00
-- url     : https://prove2.me/submissions/6bee3168-5045-4562-b48b-136821e7b323

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSolutionExpansionModFiltrationStatement
import Definitions.hex_e7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpStarOfLowTermsRemovedStatement
import Definitions.hex_91.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamElementOfCocycleRecursionStatement
import Definitions.hex_7e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOneStatement
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfCocycleSolutionTeichmullerEpsilonRootPowStatement
import Definitions.hex_47.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExpTeichmullerPowerSumFormula
import Theorems.hex_ce.hex_9a.Thm_GlobalTheory_ExpImage_zetaQ_pow_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
namespace GlobalTheory.ExpImage
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s j : ℕ) {ι : Type}
    (T : Finset ι) (c : ι → ↥(K0 K)) (m : ι → ℕ) (d : ↥(K0 K)) :
    levSum P K s j T c m d ∈ Ks K s := by
  have h0 : ∀ x : ↥(K0 K), (x : Om l) ∈ Ks K s := fun x => (le_sup_left : K0 K ≤ Ks K s) x.2
  have hζ : P.ζQ s ∈ Ks K s := by
    refine (le_sup_right : _ ≤ Ks K s) (IntermediateField.subset_adjoin _ _ ?_)
    exact zetaQ_pow_level P s
  unfold levSum
  refine add_mem (sum_mem fun i _ => mul_mem (pow_mem (natCast_mem _ _) _) (sum_mem fun a _ =>
    mul_mem (mul_mem (h0 _) (pow_mem (natCast_mem _ _) _)) (pow_mem hζ _)))
    (mul_mem (pow_mem (natCast_mem _ _) _) (h0 _))
end GlobalTheory.ExpImage
