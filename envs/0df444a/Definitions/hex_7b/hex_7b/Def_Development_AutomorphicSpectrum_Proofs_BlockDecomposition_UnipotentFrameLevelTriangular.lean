-- Prove2me | Definitions.hex_7b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFrameLevelTriangular
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFrameLevelTriangular
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:50:49.094983+00:00
-- url     : https://prove2.me/theorems/7b7b4314-37a0-5956-ab0f-108126a2ac62
-- title:
--   Unipotent Frame Level Triangular
-- statement:
--   Definitions and structural lemmas for Unipotent Frame Level Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFrameLevelTriangular.lean

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_e9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFrameIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
namespace GlobalTheory.CompanionTheory.RapidDecay
section Frame
variable {E : Type} [Field E] {n r : ℕ} {S : E →+* E} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
variable (hxx : cT S X * J * X = 0) (hxy : cT S X * J * Y = 1) (hyx : cT S Y * J * X = 1)
include hxx hxy hyx
end Frame
section Unip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
end Unip
end GlobalTheory.CompanionTheory.RapidDecay
end


