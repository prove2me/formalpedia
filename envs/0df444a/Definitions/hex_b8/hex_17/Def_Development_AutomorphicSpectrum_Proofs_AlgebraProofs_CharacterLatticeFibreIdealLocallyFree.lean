-- Prove2me | Definitions.hex_b8.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeFibreIdealLocallyFree
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeFibreIdealLocallyFree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:10.402189+00:00
-- url     : https://prove2.me/theorems/b817c32d-45b0-5b76-97dd-802e018ea531
-- title:
--   Character Lattice Fibre Ideal Locally Free
-- statement:
--   Definitions and structural lemmas for Character Lattice Fibre Ideal Locally Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeFibreIdealLocallyFree.lean

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_a5.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeSummandStatement
import Definitions.hex_cb.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
def stepCoord (Ω : Type) [Field Ω] {n : ℕ} (i : Fin n) : annSub Ω n i →ₗ[Ω] Ω :=
  (LinearMap.proj i).comp (annSub Ω n i).subtype
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal


