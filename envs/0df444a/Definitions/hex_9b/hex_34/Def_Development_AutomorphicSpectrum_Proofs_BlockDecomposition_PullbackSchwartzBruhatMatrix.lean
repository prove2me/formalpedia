-- Prove2me | Definitions.hex_9b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrix
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:28.096227+00:00
-- url     : https://prove2.me/theorems/9b34030c-e6f7-52ce-95f3-67ff8090b267
-- title:
--   Pullback Schwartz Bruhat Matrix
-- statement:
--   Definitions and structural lemmas for Pullback Schwartz Bruhat Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackSchwartzBruhatMatrix.lean

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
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
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def firstCols (X : Matrix (Fin 2) (Fin 3) F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => X i j.castSucc
end D
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair


