-- Prove2me | solution 1 for MassDataLevelSSteps.span_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:32:57.546835+00:00
-- url     : https://prove2.me/submissions/fa34f5ed-0e65-4aa6-b817-11680b6d89d1

import Mathlib
import Definitions.hex_c5.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviFixesAnisotropic
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_93.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uGrpHolds
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_59.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NLevelHolds
import Definitions.hex_8f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel
import Theorems.hex_34.hex_c5.Thm_MassDataLevelSSteps_psiV_liftS_same
import Theorems.hex_9a.hex_2a.Thm_MassDataLevelSSteps_psiV_liftS_ne
import Theorems.hex_fd.hex_52.Thm_MassDataLevelSSteps_vecV_incl
import Theorems.hex_a9.hex_9e.Thm_MassDataLevelSSteps_vecV_add
import Theorems.hex_a4.hex_94.Thm_MassDataLevelSSteps_vecV_smul
import Theorems.hex_28.hex_f7.Thm_MassDataLevelSSteps_vecV_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
open Matrix
variable (I : Formalism.MainNotions.S.AutInst)
namespace MassDataLevelSSteps
theorem _root_.solution (p : HeightOneSpectrum (𝓞 I.F)) {m : ℕ} (Y : Fin m → Fin I.n → I.E) (s : Set (Fin m))
    (u : Fin I.n → Fv I.F p ⊗[I.F] I.E) (hu : u ∈ spanR (F := I.F) (Fv I.F p) Y s) :
    ∃ U : VA I, U ∈ Submodule.span (I.E ⊗[I.F] Af I.F) ((fun a => incl I (Y a)) '' s) ∧
      PI.FinKW.vecV I p U = u ∧ ∀ v, v ≠ p → PI.FinKW.vecV I v U = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨liftS I p 1 • incl I (Y a), Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩), ?_, ?_⟩
    · rw [vecV_smul, psiV_liftS_same, one_smul, vecV_incl]
    · intro v hv
      rw [vecV_smul, psiV_liftS_ne I p v hv, zero_smul]
  | zero => exact ⟨0, Submodule.zero_mem _, vecV_zero I p, fun v _ => vecV_zero I v⟩
  | add x y _ _ hx hy =>
    obtain ⟨U, hU, h1, h2⟩ := hx
    obtain ⟨U', hU', h1', h2'⟩ := hy
    refine ⟨U + U', Submodule.add_mem _ hU hU', ?_, fun v hv => ?_⟩
    · rw [vecV_add, h1, h1']
    · rw [vecV_add, h2 v hv, h2' v hv, add_zero]
  | smul c x _ hx =>
    obtain ⟨U, hU, h1, h2⟩ := hx
    refine ⟨liftS I p c • U, Submodule.smul_mem _ _ hU, ?_, fun v hv => ?_⟩
    · rw [vecV_smul, psiV_liftS_same, h1]
    · rw [vecV_smul, h2 v hv, smul_zero]
end MassDataLevelSSteps
