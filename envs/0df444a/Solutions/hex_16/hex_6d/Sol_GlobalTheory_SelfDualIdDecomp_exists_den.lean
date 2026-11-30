-- Prove2me | solution 1 for GlobalTheory.SelfDualIdDecomp.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:58.238517+00:00
-- url     : https://prove2.me/submissions/c0731a56-4074-43b5-9e54-40ea61a59b0b

import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonDenominator
import Definitions.hex_29.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeResolutionOfIdentity
import Theorems.hex_e9.hex_92.Thm_GlobalTheory_CommonDenominatorLemma_exists_common_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SelfDualIdDecomp
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.SelfDualIdDecomp
theorem _root_.solution {N : ℕ} (L : Submodule (𝓞 E) (Fin N → E)) (hfg : L.FG) :
    ∃ b : 𝓞 E, b ≠ 0 ∧ ∀ x ∈ L, ∀ i, ∃ u : 𝓞 E, (u : E) = (b : E) * x i := by
  first
  | exact @_root_.GlobalTheory.CommonDenominatorLemma.exists_common_denominator
  | exact _root_.GlobalTheory.CommonDenominatorLemma.exists_common_denominator
  | (apply _root_.GlobalTheory.CommonDenominatorLemma.exists_common_denominator <;> assumption)
  | (intros; apply _root_.GlobalTheory.CommonDenominatorLemma.exists_common_denominator <;> assumption)
  | (intros; apply @_root_.GlobalTheory.CommonDenominatorLemma.exists_common_denominator <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.CommonDenominatorLemma.exists_common_denominator ..)
end GlobalTheory.SelfDualIdDecomp
