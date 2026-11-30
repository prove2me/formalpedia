-- Prove2me | Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedOfFormallyEtale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedOfFormallyEtale
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:49.981519+00:00
-- url     : https://prove2.me/theorems/b0a50d02-9da1-4bb5-8813-21f0d0c5873d
-- title:
--   Is Reduced Of Formally Etale
-- statement:
--   Definitions and structural lemmas for Is Reduced Of Formally Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedOfFormallyEtale.lean

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
namespace GlobalTheory.RootFibre
section
variable (R K L : Type) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]
include K
end
variable (R L Q : Type) [CommRing R] [CommRing L] [Algebra R L] [CommRing Q] [Algebra R Q] [IsDomain Q]
noncomputable def toFrac : Q ⊗[R] L →ₐ[Q] FractionRing Q ⊗[R] L :=
  Algebra.TensorProduct.map (Algebra.ofId Q (FractionRing Q)) (AlgHom.id R L)
end GlobalTheory.RootFibre


