-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.base_change_smul_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:12:02.773189+00:00
-- url     : https://prove2.me/submissions/77969ff4-c19e-4550-a27a-1386b9712e01

import Mathlib
import Definitions.hex_a6.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensCut
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f4.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalFormIntegralOnLattice
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_a2.hex_98.Thm_PI_CntNotIntW_iE_mem_O
import Theorems.hex_39.hex_4a.Thm_PI_LocLatEq_W_bc_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (L : LocSp D M) (p : PlF D)
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp} (hA : Agree δ M p) (o : 𝓞 D.host.E) (x : (VS D).V) :
    ∃ c ∈ (M p).L.O, L.bc p (o • x) = c • L.bc p x := by
  refine ⟨(D.s.atP p).ιE (o : D.host.E), ?_, ?_⟩
  · rw [hA.2.2.2.1]
    exact PI.CntNotIntW.iE_mem_O D p o
  · rw [← L.bc_smul p (o : D.host.E) x]
    congr 1
    first
    | exact (algebraMap_smul D.host.E o x).symm
    | rfl
end Formalism.L2.SG.Pf.Cnt
