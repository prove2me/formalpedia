-- Prove2me | solution 1 for GlobalTheory.TraceAnnCompact.isCompact_trace_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:41.514393+00:00
-- url     : https://prove2.me/submissions/ac9ec184-e559-4a05-9611-c44479b0605e

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Theorems.hex_ee.hex_dc.Thm_GlobalTheory_TraceAnnCompact_isCompact_ann
import Theorems.hex_76.hex_b5.Thm_GlobalTheory_TraceAnnCompact_trace_traceDual_mul
import Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion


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
open GlobalTheory GlobalTheory.TraceAnnCompact
namespace GlobalTheory.TraceAnnCompact
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (ψ : AddChar (Fv F v) ℂ),
    Continuous ψ → ψ ≠ 1 → ∀ U ∈ nhds (0 : Fv F v ⊗[F] E),
      IsCompact {l : Fv F v ⊗[F] E | ∀ t ∈ U, ψ (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (t * l)) = 1} := by
  intro F E _ _ _ _ _ v ψ hc hψ U hU
  classical
  haveI := GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion F v
  let b := Module.finBasis F E
  exact isCompact_ann (Algebra.TensorProduct.basis (Fv F v) b) (fun i => (1 : Fv F v) ⊗ₜ[F] b.traceDual i)
    (Algebra.traceForm (Fv F v) (Fv F v ⊗[F] E)) (trace_traceDual_mul (Fv F v) b) ψ hc hψ hU
end GlobalTheory.TraceAnnCompact
