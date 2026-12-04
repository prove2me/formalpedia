-- Prove2me | Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisInvariantsBcrisEqMaxUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisInvariantsBcrisEqMaxUnramified
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T09:46:32.015839+00:00
-- url     : https://prove2.me/theorems/53f64e5d-2fa6-5e38-957b-777b3d1fc436
-- title:
--   Galois Invariants Bcris Eq Max Unramified
-- statement:
--   Definitions and structural lemmas for Galois Invariants Bcris Eq Max Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisInvariantsBcrisEqMaxUnramified.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusCommStatement
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLawsStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisFrobeniusFixedFilZeroEqQpStatement
import Definitions.hex_11.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExtStatement
import Definitions.hex_f2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLawsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Polynomial
open scoped Formalism.Per
namespace GlobalTheory.MemLoc.InvCris
section Abstract
variable {k Ω B D : Type} [Field k] [Field Ω] [Algebra k Ω] [CommRing B] [CommRing D]
  {U : IntermediateField k Ω} {ι : B →+* D} {O : Ω →+* D} {u : U →+* B} {φ : B →+* B} {σ : U →ₐ[k] U}
end Abstract
variable {l : ℕ} [Fact l.Prime]
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
end GlobalTheory.MemLoc.InvCris


