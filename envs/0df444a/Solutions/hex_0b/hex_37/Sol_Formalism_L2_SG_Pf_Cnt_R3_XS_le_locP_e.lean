-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.XS_le_locP_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:33.729818+00:00
-- url     : https://prove2.me/submissions/f27b0093-dabc-4a4b-b863-a30f66389e4e

import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Theorems.hex_99.hex_ae.Thm_Formalism_L2_SG_Pf_Cnt_R3_Nd_not_mem
import Theorems.hex_9d.hex_b4.Thm_Formalism_L2_SG_Pf_Cnt_R3_Nd_mul_mem
import Theorems.hex_15.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_R3_smulO
import Theorems.hex_bf.hex_2d.Thm_Formalism_L2_SG_Pf_Cnt_R3_xs_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T : D.host.E} (F : FlagG (VS D) D.R.rS T)
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution (P : Ideal (𝓞 D.host.E)) [P.IsPrime] (hg : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P) :
    XS D F ≤ Formalism.HermitianLatticesTheory.localization₂ P (Submodule.span (𝓞 D.host.E) (Set.range F.e)) := by
  intro y hy
  refine xs_gen D F hy _ fun a x hx => ?_
  obtain ⟨o, ho⟩ := Nd_mul_mem D a hx
  refine ⟨((Nd D ^ (D.R.rS - a) : ℕ) : 𝓞 D.host.E), Nd_not_mem D hg _, ?_⟩
  rw [smulO, smul_smul, ← ho, ← smulO]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end Formalism.L2.SG.Pf.Cnt.R3
