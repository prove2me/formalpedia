-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.denseRange_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:22:53.378275+00:00
-- url     : https://prove2.me/submissions/a0d19eeb-a5f4-46e7-ac80-a547826069ea

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution [IsCMField L] :
    DenseRange (fun x : L => fun w : InfinitePlace L => w.embedding x) := by
  have hcx : ∀ w : InfinitePlace L, w.IsComplex := fun w => by
    first
    | exact NumberField.IsTotallyComplex.isComplex w
    | exact IsTotallyComplex.isComplex w
  have hd : DenseRange (algebraMap L (InfiniteAdeleRing L)) :=
    InfiniteAdeleRing.denseRange_algebraMap L
  let g : InfiniteAdeleRing L → (InfinitePlace L → ℂ) := fun a w =>
    InfinitePlace.Completion.extensionEmbedding w (a w)
  have hg : Continuous g :=
    continuous_pi fun w => (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      (continuous_apply w)
  have hs : Function.Surjective g := by
    intro y
    have h : ∀ w, ∃ a : w.Completion, InfinitePlace.Completion.extensionEmbedding w a = y w := fun w =>
      InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex (hcx w) (y w)
    choose a ha using h
    exact ⟨a, funext ha⟩
  have h := hs.denseRange.comp hd hg
  convert h using 1
  funext x
  funext w
  simp only [Function.comp_apply, g]
  first
  | exact (InfinitePlace.Completion.extensionEmbedding_coe w _).symm
  | exact (InfinitePlace.Completion.extensionEmbedding_coe w (WithAbs.equiv w |>.symm x)).symm
  | simp [InfinitePlace.Completion.extensionEmbedding_coe]
  | rfl
end PI.UnitaryGroupMassFormula.HwConjInf
