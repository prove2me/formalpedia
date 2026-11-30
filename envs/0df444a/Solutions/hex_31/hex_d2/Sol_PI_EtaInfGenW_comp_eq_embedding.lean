-- Prove2me | solution 1 for PI.EtaInfGenW.comp_eq_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:24:53.910949+00:00
-- url     : https://prove2.me/submissions/6b6dc1e7-d1d8-4f38-9dae-8ffa5f5d0c59

import Definitions.hex_63.hex_7b.Def_Formalism_PeriodIntegrals_EtaInfGen
import Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host
open PI PI.EtaInfGenW
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
namespace PI.EtaInfGenW
theorem _root_.solution (φ : L →+* ℂ) (w : InfinitePlace F) (hw : w.IsReal)
    (h : (InfinitePlace.mk φ).comap (algebraMap F L) = w) :
    φ.comp (algebraMap F L) = w.embedding := by
  rw [InfinitePlace.comap_mk] at h
  have hr : ComplexEmbedding.IsReal (φ.comp (algebraMap F L)) := by
    rw [← InfinitePlace.isReal_mk_iff, h]; exact hw
  rw [← h, InfinitePlace.embedding_mk_eq_of_isReal hr]
end PI.EtaInfGenW
