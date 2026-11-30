-- Prove2me | Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:52:13.101415+00:00
-- url     : https://prove2.me/theorems/c35c1108-0c50-520e-874d-b6fc8cc3ec3f
-- title:
--   Hilbert Degree Eq Sum Over Components
-- statement:
--   Definitions and structural lemmas for Hilbert Degree Eq Sum Over Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ChowHt.Associativity
section Length
variable {A : Type} [CommRing A]
end Length
section LocalLength
variable {R : Type} [CommRing R]
open Classical in

noncomputable def lenAt (I Q : Ideal R) : ℕ :=
  if h : Q.IsPrime then (haveI := h; localLength I Q).toNat else 0
end LocalLength
section Hilbert
variable {k : Type} [Field k] {N : ℕ}
local notation "S" => MvPolynomial (Fin N) k
end Hilbert
end GlobalTheory.ChowHt.Associativity


