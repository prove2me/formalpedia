-- Prove2me | Definitions.hex_7d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:06:14.222987+00:00
-- url     : https://prove2.me/theorems/7de34f8a-58b8-5cb9-8ce7-8c4207c6341e
-- title:
--   Central Strictly Dominant Exists
-- statement:
--   Definitions and structural lemmas for Central Strictly Dominant Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralStrictlyDominantExists.lean

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_53.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZero
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.CentralDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ}
def contractMat (l : Fin N → ℤ) (s : k) (m : Matrix (Fin N) (Fin N) k) : Matrix (Fin N) (Fin N) k :=
  Matrix.of fun i j => if l j < l i then s ^ (l i - l j).toNat * m i j else (1 : Matrix (Fin N) (Fin N) k) i j
variable {h : ℕ}
def zLevi (d : Fin h → ℕ) (w : Fin h → ℤ) : Levi k (Bl d) :=
  fun b => Matrix.GeneralLinearGroup.scalar (Fin (d b)) (Zls.unifU k ^ w b)
def lam (d : Fin h → ℕ) (hd : ∑ a, d a = N) : Fin N → ℤ :=
  fun i => -(((blk (stdBlocks d hd) i : Fin h) : ℕ) : ℤ)
end GlobalTheory.CompanionTheory.CentralDom


