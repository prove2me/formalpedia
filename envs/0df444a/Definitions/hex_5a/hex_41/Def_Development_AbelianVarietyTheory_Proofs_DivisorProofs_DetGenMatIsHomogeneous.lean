-- Prove2me | Definitions.hex_5a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGenMatIsHomogeneous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGenMatIsHomogeneous
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:34.946406+00:00
-- url     : https://prove2.me/theorems/5a415db8-2a92-4cbb-b121-79c2e4a66c1e
-- title:
--   Det Gen Mat Is Homogeneous
-- statement:
--   Definitions and structural lemmas for Det Gen Mat Is Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetGenMatIsHomogeneous.lean

import Mathlib
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace GlobalTheory.ReducedNormExists
open MvPolynomial TensorProduct
noncomputable abbrev genMat {R ι : Type} [CommRing R] [Fintype ι] {n : ℕ}
    (M : ι → Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (MvPolynomial ι R) :=
  ∑ i, (X i : MvPolynomial ι R) • (M i).map (C : R →+* MvPolynomial ι R)
end GlobalTheory.ReducedNormExists


