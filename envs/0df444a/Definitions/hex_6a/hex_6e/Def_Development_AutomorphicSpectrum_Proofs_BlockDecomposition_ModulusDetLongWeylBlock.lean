-- Prove2me | Definitions.hex_6a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusDetLongWeylBlock
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusDetLongWeylBlock
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:35.427504+00:00
-- url     : https://prove2.me/theorems/6a6e2ede-1e21-573b-9fc1-3ba4dd975e89
-- title:
--   Modulus Det Long Weyl Block
-- statement:
--   Definitions and structural lemmas for Modulus Det Long Weyl Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusDetLongWeylBlock.lean

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.DeterminantLongWeyl
open scoped NNReal
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end D
end GlobalTheory.CompanionTheory.DeterminantLongWeyl


