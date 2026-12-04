-- Prove2me | Definitions.hex_f7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignKernelCharFactorConjInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSignKernelCharFactorConjInvariant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:47:30.092473+00:00
-- url     : https://prove2.me/theorems/f781e56a-246f-5ef9-8ef2-6ed1f9af8033
-- title:
--   Local Sign Kernel Char Factor Conj Invariant
-- statement:
--   Definitions and structural lemmas for Local Sign Kernel Char Factor Conj Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSignKernelCharFactorConjInvariant.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BCT.ConjugationGramUnitary
open Formalism.UG
def gram {K : Type} [Field K] (σ : K →+* K) {n : ℕ} {ι : Type} (v : ι → (Fin n → K)) : Matrix ι ι K :=
  Matrix.of fun i j => ∑ k, σ (v i k) * v j k
end GlobalTheory.BCT.ConjugationGramUnitary
namespace GlobalTheory.BCT
open GlobalTheory.BCT.ConjugationGramUnitary
end GlobalTheory.BCT


