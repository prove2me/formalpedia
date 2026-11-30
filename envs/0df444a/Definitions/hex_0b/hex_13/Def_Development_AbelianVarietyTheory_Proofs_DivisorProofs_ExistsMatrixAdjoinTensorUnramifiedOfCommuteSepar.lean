-- Prove2me | Definitions.hex_0b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:04:31.320982+00:00
-- url     : https://prove2.me/theorems/0b13f61f-4b1f-5c18-b125-89676d2dee68
-- title:
--   Exists Matrix Adjoin Tensor Unramified Of Commute Separ
-- statement:
--   Definitions and structural lemmas for Exists Matrix Adjoin Tensor Unramified Of Commute Separ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar.lean

import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_cc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.PolyTensorCommutant
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
def algK : Algebra K (KQ p K r) := inferInstanceAs (Algebra K (K ⊗[ℚ_[p]] Qr p r))
attribute [local instance] algK
def bQ : Module.Basis (Module.Basis.ofVectorSpaceIndex ℚ_[p] (Qr p r)) K (KQ p K r) :=
  Algebra.TensorProduct.basis K (Module.Basis.ofVectorSpace ℚ_[p] (Qr p r))
end GlobalTheory.PolyTensorCommutant


