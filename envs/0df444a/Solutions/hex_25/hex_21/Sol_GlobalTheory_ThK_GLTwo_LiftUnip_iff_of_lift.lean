-- Prove2me | solution 1 for GlobalTheory.ThK.GLTwo.LiftUnip.iff_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:34:27.33106+00:00
-- url     : https://prove2.me/submissions/0e0446fc-1a3f-435a-933b-f2e798283225

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentMono
import Definitions.hex_55.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneFourierExpansion
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul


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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.GLTwo GlobalTheory.ThK.GLTwo.LiftUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.StdPar
open GlobalTheory.SiegelSet (adMat)
namespace GlobalTheory.ThK.GLTwo.LiftUnip
theorem _root_.solution {R : Type} [CommRing R] {n n₁ : ℕ} (P Q : Matrix (Fin n) (Fin n) R) (P₁ Q₁ : Matrix (Fin n₁) (Fin n₁) R)
    (x : Fin n → R) (ι : Matrix (Fin n) (Fin n₁) R) (hQP : Q * P = 1) (hPQ₁ : P₁ * Q₁ = 1)
    (hx : P *ᵥ x = x) (hι : ∀ z, ∃ a : R, P *ᵥ (ι *ᵥ z) = a • x + ι *ᵥ (P₁ *ᵥ z))
    (A : Submodule R (Fin n₁ → R)) (hA : ∀ y, y ∈ A ↔ P₁ *ᵥ y ∈ A) (w : Fin n → R) :
    (∃ (c : R) (z : Fin n₁ → R), z ∈ A ∧ w = c • x + ι *ᵥ z) ↔
      ∃ (c : R) (z : Fin n₁ → R), z ∈ A ∧ P *ᵥ w = c • x + ι *ᵥ z := by
  constructor
  · rintro ⟨c, z, hz, rfl⟩
    obtain ⟨a, ha⟩ := hι z
    exact ⟨c + a, P₁ *ᵥ z, (hA z).1 hz, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx, ha, add_smul, add_assoc]⟩
  · rintro ⟨c, z, hz, hw⟩
    obtain ⟨a, ha⟩ := hι (Q₁ *ᵥ z)
    have hz' : P₁ *ᵥ (Q₁ *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hPQ₁, Matrix.one_mulVec]
    rw [hz'] at ha
    have hQx : Q *ᵥ x = x := calc
      Q *ᵥ x = Q *ᵥ (P *ᵥ x) := by rw [hx]
      _ = x := by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    have hQι : Q *ᵥ (ι *ᵥ z) = ι *ᵥ (Q₁ *ᵥ z) - a • x := by
      have e : ι *ᵥ z = P *ᵥ (ι *ᵥ (Q₁ *ᵥ z)) - a • x := by rw [ha]; abel
      rw [e, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec, Matrix.mulVec_smul, hQx]
    refine ⟨c - a, Q₁ *ᵥ z, (hA _).2 (by rw [hz']; exact hz), ?_⟩
    calc w = Q *ᵥ (P *ᵥ w) := by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
      _ = _ := by rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, hQx, hQι, sub_smul]; abel
end GlobalTheory.ThK.GLTwo.LiftUnip
