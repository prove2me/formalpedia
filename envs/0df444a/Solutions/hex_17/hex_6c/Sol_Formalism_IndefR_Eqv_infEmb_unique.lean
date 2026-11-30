-- Prove2me | solution 1 for Formalism.IndefR.Eqv.infEmb_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:52:32.588337+00:00
-- url     : https://prove2.me/submissions/bbc0502e-139b-4ffd-8985-497ed9a8fbfd

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_a8.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfEmbUnique
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Theorems.hex_b1.hex_a8.Thm_UpperTheory_Reformulated_B_Qf27_infEmb_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField NumberField.InfinitePlace.Completion
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace Formalism.IndefR.Eqv
theorem _root_.solution {τ : E →+* ℂ} {θ θ' : Ainf F ⊗[F] E →+* ℂ} (h : IsInfEmb τ θ) (h' : IsInfEmb τ θ') : θ = θ' := by
  first | exact UpperTheory.Reformulated.B.Qf27.infEmb_unique .. | (apply UpperTheory.Reformulated.B.Qf27.infEmb_unique <;> assumption) | (intros; apply UpperTheory.Reformulated.B.Qf27.infEmb_unique <;> assumption) | (apply @UpperTheory.Reformulated.B.Qf27.infEmb_unique <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.Qf27.infEmb_unique <;> assumption) | (apply @UpperTheory.Reformulated.B.Qf27.infEmb_unique <;> first | assumption | infer_instance) | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› ‹_› ‹_› ‹_› τ θ θ' h h' | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› ‹_› ‹_› ‹_› τ θ θ' h | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› ‹_› ‹_› ‹_› τ θ θ' | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› ‹_› ‹_› ‹_› τ θ | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› ‹_› ‹_› ‹_› τ | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› ‹_› ‹_› ‹_› | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› ‹_› ‹_› | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› ‹_› | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E ‹_› | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F E | exact @UpperTheory.Reformulated.B.Qf27.infEmb_unique F
end Formalism.IndefR.Eqv
