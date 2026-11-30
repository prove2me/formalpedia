-- Prove2me | Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquiv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:05.957505+00:00
-- url     : https://prove2.me/theorems/8157da3a-222e-46fa-8e0a-b08ccfe88af2
-- title:
--   Semisimple Hecke Poly Transport Ring Equiv
-- statement:
--   Definitions and structural lemmas for Semisimple Hecke Poly Transport Ring Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
namespace GlobalTheory.KZ.Transport
variable {R S : Type} [CommRing R] [CommRing S]
def mapF (φ : R →+* S) (F : ℂ → MvPolynomial (Fin 2) R) : ℂ → MvPolynomial (Fin 2) S :=
  fun z => MvPolynomial.map φ (F z)
end GlobalTheory.KZ.Transport


