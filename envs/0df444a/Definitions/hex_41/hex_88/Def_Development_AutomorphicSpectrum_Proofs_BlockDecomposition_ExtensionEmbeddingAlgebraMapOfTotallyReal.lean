-- Prove2me | Definitions.hex_41.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionEmbeddingAlgebraMapOfTotallyReal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionEmbeddingAlgebraMapOfTotallyReal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:54:51.911148+00:00
-- url     : https://prove2.me/theorems/4188af6a-85ba-5f8e-bb41-1a3ed7ace02d
-- title:
--   Extension Embedding Algebra Map Of Totally Real
-- statement:
--   Definitions and structural lemmas for Extension Embedding Algebra Map Of Totally Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtensionEmbeddingAlgebraMapOfTotallyReal.lean

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField.AdeleRing NumberField.LiesOver TensorProduct
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
namespace GlobalTheory.CompanionTheory.RgEisSo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.CompanionTheory.RgEisSo
namespace GlobalTheory.CompanionTheory.RgEisSo
end GlobalTheory.CompanionTheory.RgEisSo


