-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.PE.hf_uMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:39:33.597059+00:00
-- url     : https://prove2.me/submissions/04556219-2b2d-4a0b-b0e4-e9351fa65a37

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
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) (a b : Fin n → ℂ) :
    hf (Formalism.REAL.Jm ε) (uMat g *ᵥ a) (uMat g *ᵥ b) = hf (Formalism.REAL.Jm ε) a b := by
  have h : (uMat g)ᴴ * Formalism.REAL.Jm ε * uMat g = Formalism.REAL.Jm ε := g.2
  unfold hf
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]
end CompanionTheory.D.gk.RF.PE
