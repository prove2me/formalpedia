-- Prove2me | solution 1 for MassDataLevelSSteps.EvalVSpec.continuous_Jt_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:20:23.725287+00:00
-- url     : https://prove2.me/submissions/22eae179-b564-484b-a9d1-a6d39047f56c

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Theorems.hex_d8.hex_36.Thm_MassDataLevelSSteps_EvalVSpec_continuous_uHom
import Theorems.hex_92.hex_fd.Thm_MassDataLevelSSteps_EvalVSpec_Jt_smul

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
open MassDataLevelSSteps.EvalVSpec
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
open Formalism.MainNotions.S (AutInst)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace MassDataLevelSSteps.EvalVSpec
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (EvalVW.Jt (E := E) (singleL v)) := by

  let τ : TopologicalSpace (Fv F v ⊗[F] E) := TopologicalSpace.induced (EvalVW.Jt (E := E) (singleL v)) inferInstance
  haveI : ContinuousSMul (Af F) (Af F ⊗[F] E) := ModuleTopology.continuousSMul _ _
  haveI : ContinuousAdd (Af F ⊗[F] E) := ModuleTopology.continuousAdd _ _
  have h1 : @ContinuousSMul (Fv F v) (Fv F v ⊗[F] E) _ _ τ := by
    letI := τ
    refine ⟨continuous_induced_rng.2 ?_⟩
    have e : (EvalVW.Jt (E := E) (singleL v)) ∘ (fun p : Fv F v × (Fv F v ⊗[F] E) => p.1 • p.2) =
        fun p => uHom v p.1 • EvalVW.Jt (E := E) (singleL v) p.2 := funext fun p => Jt_smul v p.1 p.2
    rw [e]
    exact ((continuous_uHom v).comp continuous_fst).smul (continuous_induced_dom.comp continuous_snd)
  have h2 : @ContinuousAdd (Fv F v ⊗[F] E) τ _ := by
    letI := τ
    refine ⟨continuous_induced_rng.2 ?_⟩
    have e : (EvalVW.Jt (E := E) (singleL v)) ∘ (fun p : (Fv F v ⊗[F] E) × (Fv F v ⊗[F] E) => p.1 + p.2) =
        fun p => EvalVW.Jt (E := E) (singleL v) p.1 + EvalVW.Jt (E := E) (singleL v) p.2 :=
      funext fun p => map_add _ _ _
    rw [e]
    exact (continuous_induced_dom.comp continuous_fst).add (continuous_induced_dom.comp continuous_snd)
  exact continuous_iff_le_induced.2 (sInf_le ⟨h1, h2⟩)
end MassDataLevelSSteps.EvalVSpec
