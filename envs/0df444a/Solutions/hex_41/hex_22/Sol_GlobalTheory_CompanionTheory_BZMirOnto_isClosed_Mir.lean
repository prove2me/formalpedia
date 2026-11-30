-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirOnto.isClosed_Mir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:56:15.172138+00:00
-- url     : https://prove2.me/submissions/afb49b2f-ceb6-46d8-9185-9446e883fa6e

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirOnto
open GlobalTheory.SplitWeil.Model
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZMirOnto
theorem _root_.solution (n : ℕ) : IsClosed (Mir k n : Set (GL (Fin (n + 1)) k)) := by
  obtain ⟨_, _⟩ := secondCountable_and_t2_local_field (k := k)
  have e : (Mir k n : Set (GL (Fin (n + 1)) k)) =
      {g : GL (Fin (n + 1)) k | (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n) = eLast k n} :=
    Set.ext fun g => mem_Mir_iff k g
  rw [e]
  have hval : Continuous fun g : GL (Fin (n + 1)) k => (g : Matrix (Fin (n + 1)) (Fin (n + 1)) k) := Units.continuous_val
  exact isClosed_eq (continuous_pi fun j => (continuous_apply j).comp ((continuous_apply (Fin.last n)).comp hval))
    continuous_const
end GlobalTheory.CompanionTheory.BZMirOnto
