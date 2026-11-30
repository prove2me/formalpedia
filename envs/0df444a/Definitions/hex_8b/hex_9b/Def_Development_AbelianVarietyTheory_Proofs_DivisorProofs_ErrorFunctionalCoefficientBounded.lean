-- Prove2me | Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorFunctionalCoefficientBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorFunctionalCoefficientBounded
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:46:03.854814+00:00
-- url     : https://prove2.me/theorems/8b9b9f05-fdc5-412c-a170-7e88012108dc
-- title:
--   Error Functional Coefficient Bounded
-- statement:
--   Definitions and structural lemmas for Error Functional Coefficient Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorFunctionalCoefficientBounded.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_59.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPowerStatement
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul
import Theorems.hex_8b.hex_20.Thm_Formalism_DegreeFormula_PPowSum_degFl_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
namespace GlobalTheory.FlagPoly.FunctionalForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
def degLin (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) : Pol ι N →ₗ[ℝ] ℝ where
  toFun := degFl ι N
  map_add' := PPowSum.degFl_add
  map_smul' c P := by
    rw [smul_eq_C_mul, PPowSum.degFl_C_mul]; rfl
def shLin (j : ℕ) (τ : ι) : Pol ι N →ₗ[ℝ] ℝ :=
  degLin ι N ∘ₗ ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j),
    (pderiv (R := ℝ) (τ, i)).toLinearMap
def totLin (τ : ι) : Pol ι N →ₗ[ℝ] ℝ :=
  degLin ι N ∘ₗ ∑ i : Fin N, (pderiv (R := ℝ) (τ, i)).toLinearMap
end GlobalTheory.FlagPoly.FunctionalForm


