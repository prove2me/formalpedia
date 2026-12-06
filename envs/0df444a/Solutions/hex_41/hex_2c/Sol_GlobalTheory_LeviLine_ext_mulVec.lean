-- Prove2me | solution 1 for GlobalTheory.LeviLine.ext_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:17:14.103062+00:00
-- url     : https://prove2.me/submissions/260eceb4-401d-4e9b-878b-7a8c2f1cb527

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_LeviLine_ext_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviLine
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
namespace GlobalTheory.LeviLine
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) R} (h : ∀ u : Fin n → R, A *ᵥ u = B *ᵥ u) : A = B :=
  ext_form fun u v => by rw [h]
end GlobalTheory.LeviLine
