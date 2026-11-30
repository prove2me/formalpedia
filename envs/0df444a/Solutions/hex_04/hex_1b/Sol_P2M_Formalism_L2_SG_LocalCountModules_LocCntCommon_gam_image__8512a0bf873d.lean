-- Prove2me | solution 1 for P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_image__8512a0bf873d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:08:41.803202+00:00
-- url     : https://prove2.me/submissions/4aa14191-eae0-478f-8db7-d287811256fc

import Definitions.hex_d8.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_DlRSwapZero
import Definitions.hex_ba.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemSpanOfSharp
import Theorems.hex_2c.hex_c4.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_sharp_inl
import Theorems.hex_3c.hex_55.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_sharp_inr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_58.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_Psi_mk
import Theorems.hex_18.hex_22.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omP_swap
import Theorems.hex_af.hex_b1.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_mem_perpX_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution {t : Term V M r} (hg : GoodL H t) :
    (fun p => (Psi H hg p.1, PcL' H hg p.2)) '' Gam' H t =
      GamC' M.L.O (M.L.cj : E →+* E) (H.Zhat t.f t.f') (algebraMap F E t.T) (algebraMap F E t.T') := by
  ext ⟨d, c⟩
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
    refine ⟨sharpEquiv H t (unit_gramH H hg) u, fun a => ?_, ?_⟩
    · apply Subtype.ext
      rw [sharp_inr H hg]
      exact (mem_perpX_iff H t.f' u).1 hu a
    · rw [← he]
      beta_reduce
      rw [Psi_mk]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show H.h u (omP H t.f' t.f) = _
        rw [h_omP_swap H t.f t.f' hg.2.2.2.1, lamC, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sharp_inl H hg]
      · show H.h u (t.f' (Fin.last r)) = _
        rw [sharp_inr H hg]
  · rintro ⟨Y, hY, he⟩
    set u := (sharpEquiv H t (unit_gramH H hg)).symm Y with hu
    have hYu : sharpEquiv H t (unit_gramH H hg) u = Y := by rw [hu, LinearEquiv.apply_symm_apply]
    have hX : (u : V) ∈ H.perp (H.X t.f') := by
      rw [mem_perpX_iff]
      intro a
      rw [← sharp_inr H hg, hYu, hY a]
      rfl
    refine ⟨(ddMk H t u, H.mkW t.f' ⟨u, hX⟩), ⟨u, hX, rfl⟩, ?_⟩
    rw [he]
    beta_reduce
    rw [Psi_mk, hYu]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show H.h u (omP H t.f' t.f) = _
      rw [h_omP_swap H t.f t.f' hg.2.2.2.1, lamC, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sharp_inl H hg u, hYu]
    · show H.h u (t.f' (Fin.last r)) = _
      rw [← sharp_inr H hg, hYu]
end Formalism.L2.SG.LocalCountModules.LocCntCommon
