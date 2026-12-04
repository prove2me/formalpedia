-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.span_locFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:06:44.092717+00:00
-- url     : https://prove2.me/submissions/9fe234bc-7e65-4cf7-91ae-b727a2d241f8

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_latP_MMof
import Theorems.hex_03.hex_31.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_span_le_none
import Theorems.hex_5e.hex_96.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_le_span_none
import Theorems.hex_f9.hex_28.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_span_le_some
import Theorems.hex_de.hex_6f.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_le_span_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (hA : ∀ p, Agree δ M p) (L : LocSp D M) (p : PlF D) {T T' : D.host.E}
    (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') :
    Submodule.span (M p).L.O (Set.range (locFam L δ p F0 F')) = lattice₂ L p (MMof D F0 F') := by
  rw [latP_MMof hA]
  rcases h : (M p).split with _ | g
  · exact le_antisymm (span_le_none hA L p F0 F' h) (le_span_none hA L p F0 F' h)
  · exact le_antisymm (span_le_some hA L p F0 F' h) (le_span_some hA L p F0 F' h)
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
