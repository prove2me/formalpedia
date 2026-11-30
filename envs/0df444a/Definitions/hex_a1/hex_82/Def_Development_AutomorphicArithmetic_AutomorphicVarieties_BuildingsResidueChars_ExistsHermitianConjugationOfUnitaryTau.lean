-- Prove2me | Definitions.hex_a1.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsHermitianConjugationOfUnitaryTau
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsHermitianConjugationOfUnitaryTau
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:19:11.791785+00:00
-- url     : https://prove2.me/theorems/a1828a51-ccb2-5efc-b6bc-1b87fb90f5e7
-- title:
--   Exists Hermitian Conjugation Of Unitary Tau
-- statement:
--   Definitions and structural lemmas for Exists Hermitian Conjugation Of Unitary Tau, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsHermitianConjugationOfUnitaryTau.lean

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
section Abs
variable {L A : Type} [CommRing L] [Ring A] [Algebra L A]
def Psi (t : L) (n e : A) (z : Etau L t) : A := z.re • e + z.im • (n * e)
end Abs
section Core
variable {L : Type} [CommRing L] [StarRing L]
end Core


