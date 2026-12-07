-- Prove2me | solution 1 for GlobalTheory.LieIndex.multilinear_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:55.5687+00:00
-- url     : https://prove2.me/submissions/874a35fd-261e-44b0-a08a-3374dd5e8381

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum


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
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex
namespace GlobalTheory.LieIndex
theorem _root_.solution {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} (f : MultilinearMap R (fun _ : Fin n => M) N) {S : Set M} {w : Fin n → M}
    (hw : ∀ k, w k ∈ Submodule.span R S) :
    f w ∈ Submodule.span R {z | ∃ y : Fin n → M, (∀ k, y k ∈ S) ∧ z = f y} := by
  choose c hc hs using fun k => (Finsupp.mem_span_iff_linearCombination R S (w k)).1 (hw k) |>.imp fun c h =>
    And.intro trivial h
  have : w = fun k => ∑ s ∈ (c k).support, c k s • (s : M) := funext fun k => by
    rw [← hs k, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [this, f.map_sum_finset]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [f.map_smul_univ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun k => (r k).2, rfl⟩)
end GlobalTheory.LieIndex
