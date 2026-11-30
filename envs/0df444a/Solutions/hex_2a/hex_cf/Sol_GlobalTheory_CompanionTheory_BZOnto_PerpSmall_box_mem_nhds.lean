-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZOnto.PerpSmall.box_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:30:23.77456+00:00
-- url     : https://prove2.me/submissions/1b639371-fa36-4d3a-b5ed-a03e541b7170

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_d5.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicBetaCompactInduction
import Definitions.hex_76.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRowM
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_e1.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactSubgroupSmallAnnihilator
import Theorems.hex_01.hex_06.Thm_GlobalTheory_CompanionTheory_BZOnto_PerpSmall_coe_box
import Theorems.hex_54.hex_3e.Thm_GlobalTheory_SplitWeil_cball_mem_nhds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun GlobalTheory.CompanionTheory.BZBeta GlobalTheory.CompanionTheory.BZOnto GlobalTheory.SplitWeil ValuativeRel
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZOnto GlobalTheory.CompanionTheory.BZOnto.PerpSmall
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZOnto.PerpSmall
theorem _root_.solution (m : ℕ) (s : kˣ) : (box m s : Set (Fin m → k)) ∈ 𝓝 (0 : Fin m → k) := by
  rw [coe_box]
  exact set_pi_mem_nhds Set.finite_univ fun _ _ => GlobalTheory.SplitWeil.cball_mem_nhds s
end GlobalTheory.CompanionTheory.BZOnto.PerpSmall
