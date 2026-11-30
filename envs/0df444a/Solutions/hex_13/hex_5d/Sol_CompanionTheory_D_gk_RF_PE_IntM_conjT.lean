-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.PE.IntM.conjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:24:07.110054+00:00
-- url     : https://prove2.me/submissions/17e7ea9c-0c8b-496b-8443-2cf8da1399e4

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Theorems.hex_2a.hex_fb.Thm_CompanionTheory_D_gk_RF_PE_isIntegral_star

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
namespace IntM
theorem _root_.solution {E : Type} [Field E] [StarRing E] {n : ℕ} {A : Matrix (Fin n) (Fin n) E} (hA : IntM A) :
    IntM Aᴴ := fun i j => isIntegral_star (hA j i)
end IntM
end CompanionTheory.D.gk.RF.PE
