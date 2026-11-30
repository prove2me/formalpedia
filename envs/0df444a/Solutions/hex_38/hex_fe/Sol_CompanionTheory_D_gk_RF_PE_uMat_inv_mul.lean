-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.PE.uMat_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:37:10.545607+00:00
-- url     : https://prove2.me/submissions/586b727a-57b4-4f64-8685-b79d417270f4

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF.PE
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) : uMat g⁻¹ * uMat g = 1 :=
  (g : (Matrix (Fin n) (Fin n) ℂ)ˣ).inv_mul
end CompanionTheory.D.gk.RF.PE
