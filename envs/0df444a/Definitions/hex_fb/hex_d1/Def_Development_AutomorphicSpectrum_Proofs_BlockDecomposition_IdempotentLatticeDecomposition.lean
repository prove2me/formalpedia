-- Prove2me | Definitions.hex_fb.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecomposition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:49:33.191555+00:00
-- url     : https://prove2.me/theorems/fbd18abf-4ff9-5f21-8692-e59ea9d3ce41
-- title:
--   Idempotent Lattice Decomposition
-- statement:
--   Definitions and structural lemmas for Idempotent Lattice Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLatticeDecomposition.lean

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.TorusCh.Signs
variable {R : Type} [CommRing R] (σ : R →+* R) {m : ℕ} (P : (Fin m → SignType) → R)
end GlobalTheory.CompanionTheory.TorusCh.Signs
namespace GlobalTheory.CompanionTheory.TorusCh
end GlobalTheory.CompanionTheory.TorusCh


