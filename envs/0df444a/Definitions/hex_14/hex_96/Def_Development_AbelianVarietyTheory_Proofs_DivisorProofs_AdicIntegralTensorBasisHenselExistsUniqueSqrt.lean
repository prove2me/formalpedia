-- Prove2me | Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisHenselExistsUniqueSqrt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisHenselExistsUniqueSqrt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:25:34.738907+00:00
-- url     : https://prove2.me/theorems/14967b0e-ab17-507a-8d3d-e4d845334d25
-- title:
--   Adic Integral Tensor Basis Hensel Exists Unique Sqrt
-- statement:
--   Definitions and structural lemmas for Adic Integral Tensor Basis Hensel Exists Unique Sqrt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicIntegralTensorBasisHenselExistsUniqueSqrt.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_72.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmallB
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Theorems.hex_51.hex_a0.Thm_GlobalTheory_AdicSpan_isIntB_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.AdicSpan.HenselSqrt
open IsDedekindDomain.HeightOneSpectrum WithZero
variable (v : HeightOneSpectrum ℤ) {L : Type} [Field L] [NumberField L] {κ : Type}
  (bL : Module.Basis κ ℚ L)
theorem isIntB_add {x y : v.adicCompletion ℚ ⊗[ℚ] L} (hx : IsIntB v bL x) (hy : IsIntB v bL y) :
    IsIntB v bL (x + y) := fun i => by
  rw [map_add, Finsupp.add_apply]; exact add_mem (hx i) (hy i)
theorem isIntB_neg {x : v.adicCompletion ℚ ⊗[ℚ] L} (hx : IsIntB v bL x) : IsIntB v bL (-x) := fun i => by
  rw [map_neg, Finsupp.neg_apply]; exact neg_mem (hx i)
theorem isIntB_smul {a : v.adicCompletion ℚ} (ha : a ∈ v.adicCompletionIntegers ℚ)
    {x : v.adicCompletion ℚ ⊗[ℚ] L} (hx : IsIntB v bL x) : IsIntB v bL (a • x) := fun i => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact mul_mem ha (hx i)
variable (h1 : IsIntB v bL 1) (hmul : ∀ x y, IsIntB v bL x → IsIntB v bL y → IsIntB v bL (x * y))
def lam : Subring (v.adicCompletion ℚ ⊗[ℚ] L) where
  carrier := {x | IsIntB v bL x}
  mul_mem' := fun {x y} hx hy => hmul x y hx hy
  one_mem' := h1
  add_mem' := fun hx hy => isIntB_add v bL hx hy
  zero_mem' := isIntB_zero v bL
  neg_mem' := fun hx => isIntB_neg v bL hx
def unif (π : v.adicCompletionIntegers ℚ) : lam v bL h1 hmul :=
  ⟨(π : v.adicCompletion ℚ) • 1, isIntB_smul v bL π.2 h1⟩
variable (π : v.adicCompletionIntegers ℚ) (hπ : Valued.v (π : v.adicCompletion ℚ) = exp (-1 : ℤ))
include hπ
end GlobalTheory.AdicSpan.HenselSqrt
namespace GlobalTheory.AdicSpan.HenselSqrt
open IsDedekindDomain.HeightOneSpectrum WithZero
end GlobalTheory.AdicSpan.HenselSqrt


