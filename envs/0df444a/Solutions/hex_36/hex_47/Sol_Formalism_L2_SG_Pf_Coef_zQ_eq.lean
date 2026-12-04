-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.zQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:41:28.277483+00:00
-- url     : https://prove2.me/submissions/dcb63451-f17e-415c-abf4-53b2d3570bb0

import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CountCos
import Theorems.hex_50.hex_48.Thm_Formalism_L2_SG_Pf_Coef_rhoA_mul
import Theorems.hex_ab.hex_87.Thm_Formalism_L2_SG_Pf_Coef_rhoA_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open Formalism.MainNotions.S Formalism.L2.SG.Pf.LocOrbSumPf Formalism.MainNotions.LocalOrbitGerms
open Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable (M : Loc.Model F E) {m : ℕ} (a : Loc.Pt E (m + 1))
namespace Formalism.L2.SG.Pf.Coef
theorem _root_.solution (q : Formalism.FourierDecayAlt.A5.Cos M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a)) :
    LocOrbCut.zQ M.R a q = (pairOf M a q).1.1 * a.mat * (pairOf M a q).1.2 := by
  rw [← rhoA_pt a]
  show rhoA a _ = rhoA a _ * rhoA a _ * rhoA a _
  rw [← rhoA_mul, ← rhoA_mul]
  rfl
end Formalism.L2.SG.Pf.Coef
