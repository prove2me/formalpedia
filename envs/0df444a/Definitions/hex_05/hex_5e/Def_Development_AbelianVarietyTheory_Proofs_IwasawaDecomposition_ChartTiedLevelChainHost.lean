-- Prove2me | Definitions.hex_05.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChainHost
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChainHost
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-11T05:37:47.680265+00:00
-- url     : https://prove2.me/theorems/055e5552-5094-563d-89ee-1d35dd888fb1
-- title:
--   Chart Tied Level Chain Host
-- statement:
--   Definitions and structural lemmas for Chart Tied Level Chain Host, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedLevelChainHost.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_4b.hex_03.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPreDataDyadicFrame
import Definitions.hex_37.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MoveDownLevelPrimeKeepsChartStatement
import Definitions.hex_3d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MoveDownLevelPrimeAdelicFactorisationStatement
import Definitions.hex_c1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownMoveLocalDualLatticeEqLevelPrimeStatement
import Definitions.hex_a7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MoveDownLevelFunctionalEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DnMove
set_option maxHeartbeats 4000000
end GlobalTheory.DnMove
end


