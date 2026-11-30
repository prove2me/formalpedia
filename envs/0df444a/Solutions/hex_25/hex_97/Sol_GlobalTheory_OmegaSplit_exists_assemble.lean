-- Prove2me | solution 1 for GlobalTheory.OmegaSplit.exists_assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:10:49.12338+00:00
-- url     : https://prove2.me/submissions/87a1a0a5-a394-4b04-ba7b-0bbced92712f

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_56.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVector
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.OmegaSplit
namespace GlobalTheory.OmegaSplit
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] (e : Option ι ≃ κ) :
    ∃ f : (ℂ × ((ι → ℂ) × (ι → ℂ))) × (ι × ι → ℂ) → (κ × κ → ℂ),
      MeasurePreserving f (((volume : Measure ℂ).prod
        ((volume : Measure (ι → ℂ)).prod volume)).prod volume) volume ∧
      ∀ x, f x (e none, e none) = x.1.1 ∧ (∀ a, f x (e (some a), e none) = x.1.2.1 a) ∧
        (∀ b, f x (e none, e (some b)) = x.1.2.2 b) ∧
        ∀ a b, f x (e (some a), e (some b)) = x.2 (a, b) := by
  have h1 := (volume_preserving_funUnique Unit ℂ).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => ℂ)
  have h3 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Unit ⊕ (ι ⊕ ι) => ℂ)
  have h4 := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (Unit ⊕ (ι ⊕ ι)) ⊕ (ι × ι) => ℂ)
  have h5 := volume_measurePreserving_piCongrLeft (fun _ : κ × κ => ℂ)
    ((idxEquiv ι).trans (e.prodCongr e))
  refine ⟨_, h5.comp (h4.comp ((h3.comp (h1.prod h2)).prod (MeasurePreserving.id volume))), ?_⟩
  intro x
  have key := fun y i => MeasurableEquiv.piCongrLeft_apply_apply
    ((idxEquiv ι).trans (e.prodCongr e)) (β := fun _ : κ × κ => ℂ) y i
  exact ⟨key _ (.inl (.inl ())), fun a => key _ (.inl (.inr (.inl a))),
    fun b => key _ (.inl (.inr (.inr b))), fun a b => key _ (.inr (a, b))⟩
end GlobalTheory.OmegaSplit
