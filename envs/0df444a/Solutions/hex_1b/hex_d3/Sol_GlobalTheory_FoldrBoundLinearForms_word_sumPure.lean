-- Prove2me | solution 1 for GlobalTheory.FoldrBoundLinearForms.word_sumPure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:51:41.568187+00:00
-- url     : https://prove2.me/submissions/29c5afd0-c1a9-4dd3-8849-dcc17db6f8e9

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteL2ABoundWords
import Theorems.hex_f6.hex_5d.Thm_GlobalTheory_FoldrBoundLinearForms_dS_sumPure
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_94.hex_b2.Thm_GlobalTheory_WeilL2Words_word_cons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SmVec.word_cons



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.FoldrBoundLinearForms
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable [Invertible (2 : AdeleRing (𝓞 F) F)]
namespace GlobalTheory.FoldrBoundLinearForms
theorem _root_.solution (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (ℓ : mixedEmbedding.mixedSpace F →ₗ[ℝ] ℝ)
    (hℓ : ∀ z, ψ (GlobalTheory.WeilL2Words.arch1 F z) = Complex.exp (2 * Real.pi * Complex.I * ℓ z)) {ι : Type} [Fintype ι]
    (g : ι → (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (f : ι → SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ)
    (ws : List ((κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F))) :
    GlobalTheory.WeilL2Words.word F ψ ws (GlobalTheory.ThetaSobolevBase.sumPure g f) =
      GlobalTheory.ThetaSobolevBase.sumPure g (fun i => ws.foldr (fun u x => lLin ℓ u x) (f i)) := by
  induction ws with
  | nil => rfl
  | cons h ws ih =>
    rw [GlobalTheory.WeilL2Words.word_cons, ih, dS_sumPure ψ ℓ hℓ]
    rfl
end GlobalTheory.FoldrBoundLinearForms
