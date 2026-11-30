-- Prove2me | Definitions.hex_6f.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsHermitianFormOfUnitaryRotationBasis
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsHermitianFormOfUnitaryRotationBasis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:20:05.551622+00:00
-- url     : https://prove2.me/theorems/6f9a15e1-ef6b-59c7-b43f-00a201ae9408
-- title:
--   Exists Hermitian Form Of Unitary Rotation Basis
-- statement:
--   Definitions and structural lemmas for Exists Hermitian Form Of Unitary Rotation Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsHermitianFormOfUnitaryRotationBasis.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob Matrix
namespace UpperTheory.V.Z.Sym.Glob
variable {K : Type} [Field K] {Δ τ : K}
def hh (x y : Fin 3 → Lsq K Δ) : Lsq K Δ := ∑ i, x i * star (y i)
end UpperTheory.V.Z.Sym.Glob


