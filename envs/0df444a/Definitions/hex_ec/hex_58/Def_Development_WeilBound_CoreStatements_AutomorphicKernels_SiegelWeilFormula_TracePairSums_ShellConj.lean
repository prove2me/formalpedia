-- Prove2me | Definitions.hex_ec.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_TracePairSums_ShellConj
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_TracePairSums_ShellConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:28:32.52148+00:00
-- url     : https://prove2.me/theorems/ec5802a3-4fe6-5bf7-83b8-5de5c93a32ac
-- title:
--   Shell Conj
-- statement:
--   Definitions and structural lemmas for Shell Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/TracePairSums/ShellConj.lean

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_64.hex_13.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_MeasurePreservingOfAddEquiv
import Definitions.hex_76.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_NhdsInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
open PositivityTheory.SiegelWeilFormula.SwLocFin HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter
  Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def rowMix {A : Type} [CommRing A] {n M : ℕ} (C : Matrix (Fin n) (Fin n) A) (Y : Fin n → Fin M → A) :
    Fin n → Fin M → A :=
  fun c i => ∑ k, C c k * Y k i
section Mat
variable (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {M n : ℕ}
end Mat
end PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
end


