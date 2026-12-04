-- Prove2me | solution 1 for Formalism.L2.SG.FixedDecomposition.Xs_le_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:03:51.064683+00:00
-- url     : https://prove2.me/submissions/74acc2e9-e600-4220-a8ab-e808f486bc95

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_29.hex_43.Thm_Formalism_L2_SG_FixedDecomposition_X_span
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8b.hex_01.Thm_PI_SchurPlaces_Geo_rvc_add
import Theorems.hex_23.hex_09.Thm_PI_SchurPlaces_Geo_rvc_smul
import Theorems.hex_be.hex_a4.Thm_PI_SchurPlaces_Geo_rvc_zero
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}
  (q : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.FixedDecomposition
theorem _root_.solution : spanAt X v (lf D (X.Fu u)).fl.X ≤
    Submodule.span ℂ (Set.range fun a => rv X.B.I v (X.eR a)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [X_span] at hp
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact Submodule.subset_span ⟨b, rfl⟩
  | zero =>
    show rvc X v 0 ∈ Submodule.span ℂ (Set.range fun a => rv X.B.I v (X.eR a))
    rw [rvc_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    show rvc X v (x + y) ∈ Submodule.span ℂ (Set.range fun a => rv X.B.I v (X.eR a))
    rw [rvc_add]; exact add_mem hx hy
  | smul c x _ hx =>
    show rvc X v (c • x) ∈ Submodule.span ℂ (Set.range fun a => rv X.B.I v (X.eR a))
    rw [rvc_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.L2.SG.FixedDecomposition
