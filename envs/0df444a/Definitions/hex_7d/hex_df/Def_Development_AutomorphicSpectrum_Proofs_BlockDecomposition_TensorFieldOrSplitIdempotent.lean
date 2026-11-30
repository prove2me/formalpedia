-- Prove2me | Definitions.hex_7d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:50:09.272056+00:00
-- url     : https://prove2.me/theorems/7ddfc347-dd3a-5b07-8f58-209575a7f441
-- title:
--   Tensor Field Or Split Idempotent
-- statement:
--   Definitions and structural lemmas for Tensor Field Or Split Idempotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorFieldOrSplitIdempotent.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
namespace GlobalTheory.CompanionTheory.SaGen.Dichotomy
section Core
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
end Core
section CM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end CM
end GlobalTheory.CompanionTheory.SaGen.Dichotomy


