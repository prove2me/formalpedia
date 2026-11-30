-- Prove2me | Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:07.692242+00:00
-- url     : https://prove2.me/theorems/ffefa066-8e8f-4305-9860-64de879f3f71
-- title:
--   Leaf Units Pf F
-- statement:
--   Definitions and structural lemmas for Leaf Units Pf F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfF.lean

import Definitions.hex_31.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace LateralTheory.E.E4
open Polynomial
def LeafMinpolyCoeff : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (s : L), Transcendental k s →
  ∀ (F : IntermediateField k L), F = IntermediateField.adjoin k {s} → ∀ x : L, IsIntegral (Algebra.adjoin k {s}) x →
  ∀ i : ℕ, ((minpoly F x).coeff i : L) ∈ Algebra.adjoin k {s}
end LateralTheory.E.E4


