-- Prove2me | Definitions.hex_a4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealTraceArchimedeanEmbeddingsNondegenerate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealTraceArchimedeanEmbeddingsNondegenerate
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:16:00.167484+00:00
-- url     : https://prove2.me/theorems/a41cc3b4-1b6e-56b4-b1c9-8af406a71940
-- title:
--   Real Trace Archimedean Embeddings Nondegenerate
-- statement:
--   Definitions and structural lemmas for Real Trace Archimedean Embeddings Nondegenerate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealTraceArchimedeanEmbeddingsNondegenerate.lean

import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_PlaceInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.InfTraceNondeg
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.InfTraceNondeg
example (D : D7) (ρ : D.what₂.Tau) : Formalism.MainNotions.StandardLattice.embOf D ρ = tauE D ρ := rfl
namespace GlobalTheory.InfTraceNondeg
end GlobalTheory.InfTraceNondeg


