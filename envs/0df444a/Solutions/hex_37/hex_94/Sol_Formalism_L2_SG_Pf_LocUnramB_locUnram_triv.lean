-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.locUnram_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:11.221173+00:00
-- url     : https://prove2.me/submissions/56fbf9f1-4278-43e7-ae8b-7e1b15c40372

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_9d.hex_d3.Thm_Formalism_L2_SG_Pf_LocUnramB_local_unram
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_a3.hex_96.Thm_Formalism_L2_SG_Pf_LocModel_autP_thTriv
import Theorems.hex_54.hex_02.Thm_Formalism_L2_SG_Pf_LocModel_good_cofinite
import Theorems.hex_48.hex_33.Thm_Formalism_L2_SG_Pf_LocModel_good_place
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Formalism.L2.SG.LsDatumB
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution (hA : ∀ p, Agree δ M p) (u u' : D.what₂.Word) :
    LocUnram M δ u u' (LocModel.thTriv M) := by
  intro w _
  have hall := LocModel.good_cofinite δ M hA (w.1.map Prod.fst).toFinset
  rw [Filter.eventually_cofinite] at hall
  refine ⟨hall.toFinset, fun p hp => ?_⟩
  have hg : Good δ M w p := not_not.1 (fun h => hp (hall.mem_toFinset.2 h))
  obtain ⟨hψ, w₀, hw₀, -⟩ := LocModel.good_place (D.mem u).A.T (D.mem u').A.T w p (hA p) hg.1 hg.2.1.1 hg.2.1.2
    hg.2.2.1 fun b hb k hk => hg.2.2.2 b.1 (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, rfl⟩)) k hk
  exact ⟨LocModel.autP_thTriv M p, fun τ O => local_unram _ _ w p hA hg hψ w₀ hw₀ τ O⟩
end Formalism.L2.SG.Pf.LocUnramB
