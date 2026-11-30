-- Prove2me | Definitions.hex_94.hex_f1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogBallEstimates
-- name    : CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogBallEstimates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:07:47.569063+00:00
-- url     : https://prove2.me/theorems/94f12dd0-441b-4b57-8506-9928305186aa
-- title:
--   Log Ball Estimates
-- statement:
--   Definitions and structural lemmas for Log Ball Estimates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean

import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_5b.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceCoveringDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)
abbrev VR : Type := PiLp 2 fun _ : InfinitePlace I.F × Fin I.n => ℂ
def toV : (InfinitePlace I.F → Fin I.n → ℂ) →ₗ[ℝ] VR I where
  toFun b := WithLp.toLp 2 fun p => b p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end CompanionTheory.D.gk.RF.PE
namespace CompanionTheory.D.gk.RF
open Formalism.MainNotions.S PE
end CompanionTheory.D.gk.RF


