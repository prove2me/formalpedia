-- Prove2me | Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:24.107131+00:00
-- url     : https://prove2.me/theorems/d389fad0-2f8f-5e6a-bd06-066dcaeebc96
-- title:
--   Is Int BTmul Basis
-- statement:
--   Definitions and structural lemmas for Is Int BTmul Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntBTmulBasis.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
namespace GlobalTheory.AdicSpan
def IsIntB (v : HeightOneSpectrum ℤ) {M : Type} [AddCommGroup M] [Module ℚ M] {κ : Type} (b : Module.Basis κ ℚ M)
    (y : v.adicCompletion ℚ ⊗[ℚ] M) : Prop :=
  ∀ i, (Algebra.TensorProduct.basis (v.adicCompletion ℚ) b).repr y i ∈ v.adicCompletionIntegers ℚ
end GlobalTheory.AdicSpan


