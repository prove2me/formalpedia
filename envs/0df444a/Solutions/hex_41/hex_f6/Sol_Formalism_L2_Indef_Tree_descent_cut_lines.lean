-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.descent_cut_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:42.925405+00:00
-- url     : https://prove2.me/submissions/d83c170b-1588-4445-86e8-fc1849eee6c5

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_76.hex_50.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_IndefiniteTreeX
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Theorems.hex_89.hex_52.Thm_Formalism_ExtensionFiltration_descentSlope
import Theorems.hex_4d.hex_0d.Thm_Formalism_ExtensionFiltration_goodBadCut
import Theorems.hex_d6.hex_f1.Thm_Formalism_ExtensionFiltration_rkK_pos
import Theorems.hex_9d.hex_82.Thm_Formalism_ExtensionFiltration_spanMuMin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Module NumberField Formalism.HN
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
attribute [instance] SlopeBoundParameters.fPl SlopeBoundParameters.dimNeZero
attribute [instance] SlopeBoundLiftData.fι SlopeBoundLiftData.nι
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (K V ι W κ V2 ι2 : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
    [DecidableEq ι] [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [Fintype κ] [DecidableEq κ] [AddCommGroup V2] [Module K V2] [Module (𝓞 K) V2]
    [IsScalarTower (𝓞 K) K V2] [Fintype ι2] [DecidableEq ι2]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (b' : Basis κ K W) (X' : InfinitePlace K → Matrix κ κ ℂ)
    (b2 : Basis ι2 K V2) (X2 : InfinitePlace K → Matrix ι2 ι2 ℂ)
    (hX : ∀ v, IsUnit (X v).det) (hX' : ∀ v, IsUnit (X' v).det) (hX2 : ∀ v, IsUnit (X2 v).det)
    (φ : V →ₗ[K] W) (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (N Mb : Submodule (𝓞 K) V2) (e : V2 →ₗ[K] V2) (g : ℕ) (P Λ : ℝ)
    (hA : A.FG) (hB : B.FG) (hN : N.FG) (hMb : Mb.FG) (hA0 : A ≠ ⊥) (hN0 : N ≠ ⊥)
    (hinj : Function.Injective φ) (hmap : A.map (φ.restrictScalars (𝓞 K)) ≤ B) (hht : htMap b X b' X' φ ≤ P)
    (hmuB : muDef b' X' B = muDef b2 X2 N) (hminB : muMinDef b' X' B = muMinDef b2 X2 N)
    (hrk : rkK A ≤ rkK B)
    (hspan : ∃ s : Set V2, s ⊆ (N : Set V2) ∧ (∀ x ∈ s, ∀ v, Formalism.HermitianLatticesTheory.normAt b2 X2 v x ≤ Real.exp Λ) ∧
        (N : Set V2) ⊆ (Submodule.span K s : Set V2))
    (hg : 1 ≤ g) (hee : e ∘ₗ e = e)
    (hsa : ∀ v x y, Formalism.HermitianLatticesTheory.majAt b2 X2 v (e x) y = Formalism.HermitianLatticesTheory.majAt b2 X2 v x (e y))
    (hint : ∀ x ∈ N, (g : K) • e x ∈ N) (hNM : N ≤ Mb) :
    (0 : ℝ) < (rkK A : ℝ) ∧ (rkK A : ℝ) ≤ (rkK B : ℝ) ∧
    (rkK A : ℝ) * (muDef b X A - P) + ((rkK B : ℝ) - (rkK A : ℝ)) * (-(2 * Λ)) ≤ (rkK B : ℝ) * muDef b2 X2 N ∧
    (0 : ℝ) < (rkK N : ℝ) ∧
    (rkK N : ℝ) = (rkK (N ⊓ (LinearMap.range e).restrictScalars (𝓞 K)) : ℝ) +
      (rkK (N ⊓ (LinearMap.ker e).restrictScalars (𝓞 K)) : ℝ) ∧
    (0 : ℝ) ≤ (rkK (N ⊓ (LinearMap.ker e).restrictScalars (𝓞 K)) : ℝ) ∧
    (rkK N : ℝ) * muDef b2 X2 N ≤
      (rkK (N ⊓ (LinearMap.range e).restrictScalars (𝓞 K)) : ℝ) *
        muDef b2 X2 (N ⊓ (LinearMap.range e).restrictScalars (𝓞 K)) +
      (rkK (N ⊓ (LinearMap.ker e).restrictScalars (𝓞 K)) : ℝ) * (muMaxDef b2 X2 Mb + 2 * Real.log g) := by
  have hDS := Formalism.ExtensionFiltration.descentSlope K V ι W κ b X b' X' hX hX' φ A B hA hB hA0 hinj hmap
  have hSM := Formalism.ExtensionFiltration.spanMuMin K V2 ι2 b2 X2 hX2 N Λ hN hN0 hspan
  obtain ⟨hr, hdeg, hmax⟩ := Formalism.ExtensionFiltration.goodBadCut K V2 ι2 b2 X2 hX2 e g N hN hg hee hsa hint
  have hmax' := hmax Mb hMb hNM
  have hrA : (0 : ℝ) < (rkK A : ℝ) := by exact_mod_cast Formalism.ExtensionFiltration.rkK_pos b A hA0
  have hrN : (0 : ℝ) < (rkK N : ℝ) := by exact_mod_cast Formalism.ExtensionFiltration.rkK_pos b2 N hN0
  have hrAB : (rkK A : ℝ) ≤ (rkK B : ℝ) := by exact_mod_cast hrk
  rw [hmuB, hminB] at hDS
  have e1 : (rkK A : ℝ) * (muDef b X A - P) ≤ (rkK A : ℝ) * (muDef b X A - htMap b X b' X' φ) :=
    mul_le_mul_of_nonneg_left (by linarith) hrA.le
  have e2 : ((rkK B : ℝ) - (rkK A : ℝ)) * (-(2 * Λ)) ≤ ((rkK B : ℝ) - (rkK A : ℝ)) * muMinDef b2 X2 N :=
    mul_le_mul_of_nonneg_left hSM (by linarith)
  have hsum : (rkK N : ℝ) = (rkK (N ⊓ (LinearMap.range e).restrictScalars (𝓞 K)) : ℝ) +
      (rkK (N ⊓ (LinearMap.ker e).restrictScalars (𝓞 K)) : ℝ) := by exact_mod_cast hr.symm
  refine ⟨hrA, hrAB, by linarith, hrN, hsum, by positivity, by nlinarith⟩
end Formalism.L2.Indef.Tree
