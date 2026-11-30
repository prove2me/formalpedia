-- Prove2me | Definitions.hex_fd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetIsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetIsIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:42:54.474981+00:00
-- url     : https://prove2.me/theorems/fd742274-6b4c-5945-997b-caef56752385
-- title:
--   Tensor Power First Factor Adjoin Finset Is Integral
-- statement:
--   Definitions and structural lemmas for Tensor Power First Factor Adjoin Finset Is Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPowerFirstFactorAdjoinFinsetIsIntegral.lean

import Mathlib
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstAndFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
namespace GlobalTheory.EtC
theorem firstAndFinite_isIntegral (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] (k : ℕ) (F : Finset A) :
    Algebra.IsIntegral R (firstAndFinite R A k F) := by
  unfold firstAndFinite
  apply Algebra.IsIntegral.adjoin
  rintro x (⟨a, rfl⟩ | hx)
  · exact (Algebra.IsIntegral.isIntegral a).map _
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a, -, rfl⟩ := hi
    exact (Algebra.IsIntegral.isIntegral a).map _
end GlobalTheory.EtC
example : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsIntegral R A] (k : ℕ) (F : Finset A), Algebra.IsIntegral R (firstAndFinite R A k F) := GlobalTheory.EtC.firstAndFinite_isIntegral


