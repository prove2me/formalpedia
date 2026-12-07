-- Prove2me | solution 1 for GlobalTheory.OffVLocalWeights.exists_trig_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:14:50.887055+00:00
-- url     : https://prove2.me/submissions/e58bc38a-21f4-4cb2-b7b4-8dfbdf93e43b

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_56.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodingerStatement
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_8e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrigPolynomialIndicatorAwayFromPlaceStatement
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSmoothBumpWithTrigonometricExpansionStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizingWeightEqualOffPlaceMasses
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open ValuativeRel
open scoped GlobalTheory.VacAny
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.OffVLocalWeights
namespace GlobalTheory.OffVLocalWeights
theorem _root_.solution : ∀ {X B : Type} [AddCommMonoid B] [DecidableEq B] (χ : B → X → ℂ),
    (∀ b b' x, χ (b + b') x = χ b x * χ b' x) → ∀ (s₁ s₂ : Finset B) (c₁ c₂ : B → ℂ),
    ∃ (s : Finset B) (c : B → ℂ), (∀ b ∈ s, ∃ b₁ ∈ s₁, ∃ b₂ ∈ s₂, b = b₁ + b₂) ∧
      ∀ x, ∑ b ∈ s, c b * χ b x = (∑ b ∈ s₁, c₁ b * χ b x) * (∑ b ∈ s₂, c₂ b * χ b x) := by
  intro X B _ _ χ hχ s₁ s₂ c₁ c₂
  refine ⟨Finset.image (fun p : B × B => p.1 + p.2) (s₁ ×ˢ s₂),
    fun b => ∑ p ∈ (s₁ ×ˢ s₂).filter (fun p => p.1 + p.2 = b), c₁ p.1 * c₂ p.2, ?_, ?_⟩
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact ⟨p.1, h1, p.2, h2, rfl⟩
  · intro x
    have hb : ∀ b, (∑ p ∈ (s₁ ×ˢ s₂).filter (fun p => p.1 + p.2 = b), c₁ p.1 * c₂ p.2) * χ b x =
        ∑ p ∈ (s₁ ×ˢ s₂).filter (fun p => p.1 + p.2 = b), c₁ p.1 * c₂ p.2 * χ (p.1 + p.2) x := by
      intro b
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    simp_rw [hb]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun p : B × B => p.1 + p.2)
      (fun p hp => Finset.mem_image_of_mem _ hp), Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hχ]
    ring
end GlobalTheory.OffVLocalWeights
