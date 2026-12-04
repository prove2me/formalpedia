-- Prove2me | Definitions.hex_58.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityBoundUnramified
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityBoundUnramified
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:38:13.948472+00:00
-- url     : https://prove2.me/theorems/58d08304-838c-5a0a-a218-3f3c37c62093
-- title:
--   Multiplicity Bound Unramified
-- statement:
--   Definitions and structural lemmas for Multiplicity Bound Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardHermitianMatricesModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc
namespace GlobalTheory.CompanionTheory.GunrNuBound
variable {R : Type} [CommRing R]
def bf (σ : R →+* R) {n : ℕ} (H : Matrix (Fin n) (Fin n) R) (w z : Fin n → R) : R :=
  ∑ i, ∑ l, w i * H i l * σ (z l)
def lvl (σ : R →+* R) (ϖ : R) (n k j : ℕ) : Set (Matrix (Fin n) (Fin n) (R ⧸ lev ϖ k)) :=
  {B | ∃ H : Matrix (Fin n) (Fin n) R, cT σ H = H ∧ B = red ϖ k (ϖ ^ (k - j) • H)}
end GlobalTheory.CompanionTheory.GunrNuBound


