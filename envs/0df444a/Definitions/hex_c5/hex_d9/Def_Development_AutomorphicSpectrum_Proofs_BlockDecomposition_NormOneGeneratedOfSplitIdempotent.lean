-- Prove2me | Definitions.hex_c5.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:53:25.101053+00:00
-- url     : https://prove2.me/theorems/c5d95b7f-ac0b-545f-9779-36bbbce5fc5d
-- title:
--   Norm One Generated Of Split Idempotent
-- statement:
--   Definitions and structural lemmas for Norm One Generated Of Split Idempotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfSplitIdempotent.lean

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
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
namespace GlobalTheory.CompanionTheory.SaGen.NormOneSplit
section Ring
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Nontrivial R] [Algebra K R]
end Ring
end GlobalTheory.CompanionTheory.SaGen.NormOneSplit


