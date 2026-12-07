-- Prove2me | solution 1 for GlobalTheory.T.trace_character_annihilator_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:48.265482+00:00
-- url     : https://prove2.me/submissions/983f2e9a-6f48-48f2-8d68-84f9c1d32039

import Mathlib
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_0c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompactStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_08.hex_6d.Thm_GlobalTheory_TraceAnnCompact_isCompact_trace_ann


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (ψ : AddChar (Fv F v) ℂ),
    Continuous ψ → ψ ≠ 1 → ∀ U ∈ nhds (0 : Fv F v ⊗[F] E),
      IsCompact {l : Fv F v ⊗[F] E | ∀ t ∈ U, ψ (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (t * l)) = 1} := by
  first | exact @GlobalTheory.TraceAnnCompact.isCompact_trace_ann | exact GlobalTheory.TraceAnnCompact.isCompact_trace_ann | (intros; apply GlobalTheory.TraceAnnCompact.isCompact_trace_ann <;> assumption)
end _root_.GlobalTheory.T
