-- Prove2me | Definitions.hex_5f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSymCoeffLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSymCoeffLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:56.749244+00:00
-- url     : https://prove2.me/theorems/5fb86de4-9d62-5b78-b81d-088b6f62f39e
-- title:
--   Norm Sym Coeff Le
-- statement:
--   Definitions and structural lemmas for Norm Sym Coeff Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSymCoeffLe.lean

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
namespace GlobalTheory.CompanionTheory.HalfIntWeight
open Finset
noncomputable def symCoeff (r : ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ range (2 * j + 1), r ^ ((i : ℤ) - (j : ℤ))
end GlobalTheory.CompanionTheory.HalfIntWeight


