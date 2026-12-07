-- Prove2me | Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:18.079843+00:00
-- url     : https://prove2.me/theorems/7a56fc14-0a4a-574c-8722-3e8a0b596463
-- title:
--   Root Count Eq Card Zmod
-- statement:
--   Definitions and structural lemmas for Root Count Eq Card Zmod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean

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
open Finset
namespace GlobalTheory.CompanionTheory.SquareRootCount
def rootCount (n : ℤ) (e : ℕ) : ℕ :=
  ((range e).filter fun x : ℕ => (e : ℤ) ∣ (x : ℤ) ^ 2 - n).card
noncomputable def addCharAt (d : ℕ) (t : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (d : ℂ))
noncomputable def rootSum (n : ℤ) (d : ℕ) : ℂ :=
  ∑ x ∈ range d, ∑ r ∈ (range d).filter (fun r : ℕ => Nat.Coprime r d),
    addCharAt d ((r : ℤ) * ((x : ℤ) ^ 2 - n))
end GlobalTheory.CompanionTheory.SquareRootCount


