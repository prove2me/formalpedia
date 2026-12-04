-- Prove2me | Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExp
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:17:58.11068+00:00
-- url     : https://prove2.me/theorems/86d05c7d-56c8-5b16-8f2a-6d93ec59ec07
-- title:
--   Levi Modulus One Linear Reductive Exp Mul Exp
-- statement:
--   Definitions and structural lemmas for Levi Modulus One Linear Reductive Exp Mul Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviModulusOneLinearReductiveExpMulExp.lean

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_df.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceConjTransposeStatement
import Definitions.hex_de.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceExpSmulStatement
import Definitions.hex_a1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomialStatement
import Definitions.hex_a8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryExistsSkewLogStatement
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace GlobalTheory.LeviPolar
open Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.FlagLeviGroup
variable {n a : ℕ} {ε : Fin n → Bool}
def keepAlg (V : Submodule ℂ (Fin n → ℂ)) : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ y ∈ V, A *ᵥ y ∈ V}
  mul_mem' := fun {A B} hA hB y hy => by
    rw [Set.mem_setOf_eq] at hA hB
    rw [← Matrix.mulVec_mulVec]; exact hA _ (hB y hy)
  add_mem' := fun {A B} hA hB y hy => by
    rw [Matrix.add_mulVec]; exact V.add_mem (hA y hy) (hB y hy)
  algebraMap_mem' := fun c y hy => by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]; exact V.smul_mem c hy
def jUnit (ε : Fin n → Bool) : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨Jm ε, Jm ε, Jm_mul_self ε, Jm_mul_self ε⟩
end GlobalTheory.LeviPolar


