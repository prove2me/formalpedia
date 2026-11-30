-- Prove2me | solution 1 for MassDataLevelSSteps.EvalVW.continuous_secM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:55:50.70784+00:00
-- url     : https://prove2.me/submissions/0a56f5bd-ddf7-423a-8f1a-13300b4b7c87

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open MassDataLevelSSteps.EvalVW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
variable (j : R' →ₗ[F] R)
variable {j}
variable {n : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable (hj : ∀ x y, j (x * y) = j x * j y)
namespace MassDataLevelSSteps.EvalVW
theorem _root_.solution [TopologicalSpace R] [TopologicalSpace R'] (hc : Continuous (Jt (E := E) j)) :
    Continuous (secM (E := E) (n := n) j) := by
  haveI : ContinuousAdd (R ⊗[F] E) := ModuleTopology.continuousAdd R _
  exact (continuous_id.matrix_map hc).add continuous_const
end MassDataLevelSSteps.EvalVW
