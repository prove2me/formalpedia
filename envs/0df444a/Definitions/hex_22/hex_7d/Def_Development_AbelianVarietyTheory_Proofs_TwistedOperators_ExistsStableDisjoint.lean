-- Prove2me | Definitions.hex_22.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableDisjoint
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableDisjoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:16:25.942954+00:00
-- url     : https://prove2.me/theorems/227d9709-8ea5-4af3-9f40-b7759c57c02e
-- title:
--   Exists Stable Disjoint
-- statement:
--   Definitions and structural lemmas for Exists Stable Disjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsStableDisjoint.lean

import Mathlib
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenericDetPowMulHw
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Definitions.hex_32.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSemisimpleRepresentationTprodOfIsIrreducibleAl
import Theorems.hex_7f.hex_17.Thm_Formalism_GradedWeylDivisibility_LFocks_C_mul_left
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching GlobalTheory.GLDuality
open Formalism.REAL (fockF)
open scoped DirectSum TensorProduct Kronecker Matrix
noncomputable section
namespace GlobalTheory.GLDuality.Compl
def fockLin {σ : Type} (g : MvPolynomial σ ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun f := fockF f g
  map_add' _ _ := Formalism.REAL.fischerInner_add_left _ _ _
  map_smul' c f := by
    rw [smul_eq_C_mul, LFocks_C_mul_left]
    rfl
def orth {σ : Type} (K : Submodule ℂ (MvPolynomial σ ℂ)) : Submodule ℂ (MvPolynomial σ ℂ) :=
  ⨅ m : K, LinearMap.ker (fockLin (m : MvPolynomial σ ℂ))
end GlobalTheory.GLDuality.Compl


