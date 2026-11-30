-- Prove2me | solution 1 for GlobalTheory.InvDecay.ext_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:55:59.803453+00:00
-- url     : https://prove2.me/submissions/3018e1d0-d059-4927-9c34-ec2525fe7f72

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.InvDecay
theorem _root_.solution (y : mixedEmbedding.mixedSpace F) (w : InfinitePlace F) :
    InfinitePlace.Completion.extensionEmbedding w ((eM F).symm y w) =
      if h : w.IsReal then (y.1 ⟨w, h⟩ : ℂ) else y.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ := by
  split_ifs with h
  · rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply h]
    exact congrArg _ (congrFun (congrArg Prod.fst ((eM F).apply_symm_apply y)) ⟨w, h⟩)
  · have := congrFun (congrArg Prod.snd ((eM F).apply_symm_apply y)) ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
    rw [← this]
    rfl
end GlobalTheory.InvDecay
