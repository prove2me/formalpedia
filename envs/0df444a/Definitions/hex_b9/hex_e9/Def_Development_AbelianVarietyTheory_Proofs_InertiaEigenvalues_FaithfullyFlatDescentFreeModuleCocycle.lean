-- Prove2me | Definitions.hex_b9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatDescentFreeModuleCocycle
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatDescentFreeModuleCocycle
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T07:00:11.660501+00:00
-- url     : https://prove2.me/theorems/b9e931ea-8516-578e-a97d-66952747cd67
-- title:
--   Faithfully Flat Descent Free Module Cocycle
-- statement:
--   Definitions and structural lemmas for Faithfully Flat Descent Free Module Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FaithfullyFlatDescentFreeModuleCocycle.lean

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_f5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SpanSingletonEqTopIffIsUnitOfIsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace GlobalTheory.CocycleDescent
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {d : ℕ}
noncomputable def defect (ε : Matrix (Fin d) (Fin d) (B ⊗[A] B)) :
    (Fin d → B) →ₗ[A] (Fin d → B ⊗[A] B) :=
  (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toLinearMap.compLeft (Fin d) -
    (ε.mulVecLin.restrictScalars A) ∘ₗ
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toLinearMap.compLeft (Fin d)
end GlobalTheory.CocycleDescent


