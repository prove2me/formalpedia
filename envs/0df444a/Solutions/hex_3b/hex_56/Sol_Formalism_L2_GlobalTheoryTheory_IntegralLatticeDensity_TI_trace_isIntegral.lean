-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI.trace_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:21:35.888918+00:00
-- url     : https://prove2.me/submissions/a2f2af45-8914-4abb-9f66-cebe6014caf5

import Mathlib
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith
import Definitions.hex_af.hex_92.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrdUnimod
import Definitions.hex_e3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonicAevalEqZero
import Definitions.hex_b8.hex_ae.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_IntegralTrace_isIntegral_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
open Polynomial NumberField Matrix
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
theorem _root_.solution {E : Type*} [Field E] [NumberField E] (φ : E →+* ℂ) {n : ℕ}
    (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (M : Matrix (Fin n) (Fin n) E) (hM : ∀ x ∈ L, M *ᵥ x ∈ L) : IsIntegral ℤ M.trace := by
  first | exact GlobalTheory.IntegralTrace.isIntegral_trace .. | (apply GlobalTheory.IntegralTrace.isIntegral_trace <;> assumption) | (intros; apply GlobalTheory.IntegralTrace.isIntegral_trace <;> assumption) | (apply @GlobalTheory.IntegralTrace.isIntegral_trace <;> assumption) | (intros; apply @GlobalTheory.IntegralTrace.isIntegral_trace <;> assumption) | (apply @GlobalTheory.IntegralTrace.isIntegral_trace <;> first | assumption | infer_instance) | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› ‹_› φ n L hfg hsp M hM | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› ‹_› φ n L hfg hsp M | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› ‹_› φ n L hfg hsp | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› ‹_› φ n L hfg | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› ‹_› φ n L | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› ‹_› φ n | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› ‹_› φ | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› ‹_› | exact @GlobalTheory.IntegralTrace.isIntegral_trace E ‹_› | exact @GlobalTheory.IntegralTrace.isIntegral_trace E
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
