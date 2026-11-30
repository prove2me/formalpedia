-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo.isCompact_nearSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:07:40.140265+00:00
-- url     : https://prove2.me/submissions/93668ccf-4f4d-4398-b6a9-682ff9a4c246

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_6f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulMemBall
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_65.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupOpenCompact
import Theorems.hex_c4.hex_a8.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_Topo_isCompact_ballMat
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_Topo_nearSet_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Onto GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo
open GlobalTheory.SplitWeil Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo
theorem _root_.solution (s : kˣ) (m : ℕ) : IsCompact (nearSet (k := k) s m) := by
  rw [nearSet_eq]
  exact (Homeomorph.subRight (1 : Matrix (Fin m) (Fin m) k)).isCompact_preimage.2 (isCompact_ballMat s m)
end GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo
