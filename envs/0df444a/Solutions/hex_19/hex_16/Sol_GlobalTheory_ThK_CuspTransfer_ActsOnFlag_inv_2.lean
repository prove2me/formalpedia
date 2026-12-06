-- Prove2me | solution 2 for GlobalTheory.ThK.CuspTransfer.ActsOnFlag.inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T04:41:52.646842+00:00
-- url     : https://prove2.me/submissions/edf7826a-fa88-4fc7-9d1b-eae8379f8a17

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_18.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfClosedCoords
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer
variable {R : Type*} [CommRing R] {n m : ℕ} (x : Fin n → R) (ι : Matrix (Fin n) (Fin m) R)
variable {x ι} {g g' : Matrix (Fin n) (Fin n) R} {t t' : R} {h h' : Matrix (Fin m) (Fin m) R}
theorem solution (H : ActsOnFlag x ι g t h) (hg : g' * g = 1) (ht : t' * t = 1) (hh : h * h' = 1) :
    ActsOnFlag x ι g' t' h' := by
  have hx : g' *ᵥ x = t' • x := by
    have h1 : t • (g' *ᵥ x) = x := by
      rw [← Matrix.mulVec_smul, ← H.1, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
    calc
      g' *ᵥ x = (t' * t) • (g' *ᵥ x) := by rw [ht, one_smul]
      _ = t' • (t • (g' *ᵥ x)) := mul_smul t' t _
      _ = t' • x := by rw [h1]
  refine ⟨hx, fun z => ?_⟩
  rcases H.2 (h' *ᵥ z) with ⟨a, ha⟩
  rw [Matrix.mulVec_mulVec z h h', hh, Matrix.one_mulVec] at ha
  have h2 := congr_arg (g' *ᵥ ·) ha
  rw [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hx, smul_smul] at h2
  refine ⟨-(a * t'), ?_⟩
  rw [neg_smul, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq h2.symm
