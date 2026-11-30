-- Prove2me | solution 1 for GlobalTheory.ScalLeft.leviTwo_scalar_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:43:04.293626+00:00
-- url     : https://prove2.me/submissions/14f62e45-862b-45dd-ac6c-d5c92281106a

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ScalLeft
theorem _root_.solution (ϖ : kˣ) (m : Type) [Fintype m] [DecidableEq m] :
    leviTwo k (Fin 1) m (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) =
      fun j => GeneralLinearGroup.scalar (Two (Fin 1) m j) (cond j 1 ϖ) := by
  funext j
  cases j
  · rfl
  · exact (map_one (GeneralLinearGroup.scalar m)).symm
end GlobalTheory.ScalLeft
