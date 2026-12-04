-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.hf_atV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:40:34.598234+00:00
-- url     : https://prove2.me/submissions/e05aa600-19d8-4505-96da-a21e32db0c26

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Theorems.hex_b4.hex_f4.Thm_CompanionTheory_D_gk_RF_star_atV_vecMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.SG.Pf.Tau
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF
theorem _root_.solution (v : InfinitePlace I.F) (u : Fin I.n → I.E) (z : Fin I.n → ℂ) :
    hf (Formalism.REAL.Jm (I.ε v)) (atV I v u) z = (fun i => I.φ v ((star u ᵥ* I.J) i)) ⬝ᵥ (I.P v *ᵥ z) := by
  rw [hf, dotProduct_mulVec, star_atV_vecMul, dotProduct_mulVec]
end CompanionTheory.D.gk.RF
