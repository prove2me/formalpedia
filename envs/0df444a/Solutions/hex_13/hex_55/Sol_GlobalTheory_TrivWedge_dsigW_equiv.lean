-- Prove2me | solution 1 for GlobalTheory.TrivWedge.dsigW_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:36:30.552471+00:00
-- url     : https://prove2.me/submissions/92c2f130-227d-4557-b98a-a01412cb5d3e

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_f8.hex_32.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionParametersStatement
import Definitions.hex_99.hex_d8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesParameterUniqueStatement
import Definitions.hex_35.hex_f1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionInjectiveParameters
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGaps
import Theorems.hex_b1.hex_94.Thm_GlobalTheory_TrivWedge_dsig_equiv
import Theorems.hex_e2.hex_43.Thm_Gp91_GlobalTheory_DSInequiv_dsig_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TrivWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {R R' : Rep k r}
namespace GlobalTheory.TrivWedge
theorem _root_.solution (U : R.H ≃ₗᵢ[ℂ] R'.H) (hU : ∀ g ∈ GG k r, ∀ x, U (R.σ g x) = R'.σ g (U x))
    (W : List (Mx k r)) (hW : ∀ X ∈ W, PI.UpqRep.InLieHpk k r X) (v : R.H) :
    PI.UpqRep.dsigW (k := k) (r := r) R'.σ W (U v) = U (PI.UpqRep.dsigW (k := k) (r := r) R.σ W v) := by
  induction W with
  | nil => rfl
  | cons X W ih =>
    have hW' : ∀ Y ∈ W, PI.UpqRep.InLieHpk k r Y := fun Y hY => hW Y (List.mem_cons_of_mem _ hY)
    show PI.UpqRep.dsig R'.σ X (PI.UpqRep.dsigW R'.σ W (U v)) = U (PI.UpqRep.dsig R.σ X _)
    rw [ih hW', dsig_equiv U hU (hW X List.mem_cons_self)]
end GlobalTheory.TrivWedge
