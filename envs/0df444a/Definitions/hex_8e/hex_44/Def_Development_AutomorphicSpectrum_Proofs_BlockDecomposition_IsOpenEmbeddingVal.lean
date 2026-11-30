-- Prove2me | Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenEmbeddingVal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenEmbeddingVal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:39:21.199347+00:00
-- url     : https://prove2.me/theorems/8e447abc-019a-52cb-942e-ae6260cdd78d
-- title:
--   Is Open Embedding Val
-- statement:
--   Definitions and structural lemmas for Is Open Embedding Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenEmbeddingVal.lean

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1
namespace GlobalTheory.CompanionTheory.HeckeFin
variable (L : Type) [Field L] [NumberField L]
def infIdele : (InfiniteAdeleRing L)ˣ →* Ideles L :=
  Units.map (MonoidHom.inl (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L))
variable {L}
end GlobalTheory.CompanionTheory.HeckeFin


