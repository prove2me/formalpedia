-- Prove2me | solution 1 for GlobalTheory.T.allPositive_model_finiteDimensional_compactType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:35:17.20776+00:00
-- url     : https://prove2.me/submissions/1a8f6b60-583b-43b4-a92f-f47f2187f229

import Mathlib
import Definitions.hex_e0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AllPositiveModelFiniteDimensionalCompactType
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AllPositiveModelFiniteDimensionalCompactTypeStatement
import Theorems.hex_c2.hex_46.Thm_GlobalTheory_CompactModel_model_allPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (τ : D.what₂.Tau), M.ε τ = allPos V.rank → FiniteDimensional ℂ (M.H τ) ∧ M.sm τ = ⊤ ∧ IsURepOn (UJset (allPos V.rank)) (M.σ τ) ∧ IsKTypeOf (allPos V.rank) (M.σ τ) (Formalism.QuantumDeterminants.lowK (allPos V.rank) (M.lam τ)) ⊤ := by
  first | exact @GlobalTheory.CompactModel.model_allPos | exact GlobalTheory.CompactModel.model_allPos | (intros; apply GlobalTheory.CompactModel.model_allPos <;> assumption)
end _root_.GlobalTheory.T
