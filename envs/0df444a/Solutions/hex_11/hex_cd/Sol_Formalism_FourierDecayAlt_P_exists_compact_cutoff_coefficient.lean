-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.exists_compact_cutoff_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:06:47.880318+00:00
-- url     : https://prove2.me/submissions/3115ed3d-acd1-4eee-8dcc-23edcfdc6cf7

import Definitions.hex_df.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOf
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_4b.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsCompactCutoffCoefficient
import Theorems.hex_75.hex_0f.Thm_Formalism_FourierDecayAlt_P_PBI_cutD_ne
import Theorems.hex_85.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBI_cutD_cpt
import Theorems.hex_7c.hex_ba.Thm_Formalism_FourierDecayAlt_P_PBI_vector_eq_of_cutoff
import Theorems.hex_9d.hex_51.Thm_Formalism_FourierDecayAlt_P_PBI_slice_eq_of_cutoff
import Theorems.hex_65.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBI_det_ptMatN_ne
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBI
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (hF : KB.CptCoef p.T.base F) (h : C.LPt) (hh : D.IsLocPt h P.r) :
    ∃ F₁ : B.Mat P.k P.r → (Wq →L[ℂ] Wp), KB.CptCoef p.T.base F₁ ∧
      (∀ w, KB.CutWord P p.l0 w → ∀ (e : Wd.Ix (Fin w.length)) (Cb : ℝ), KB.InDDplus2 P p.l0 p.T.base Cb p.Θ →
        ∀ ζ : ℂ, p.V (p.Θ.Θ w e F) (h ++ [(1, ζ)]) = p.V (p.Θ.Θ w e F₁) (h ++ [(1, ζ)])) ∧
      (∀ (w : List C.Letter) (e : Wd.Ix (Fin w.length)),
        KB.slv p.T F P.r le_rfl w h hh.2 e = KB.slv p.T F₁ P.r le_rfl w h hh.2 e) ∧
      ∃ K : Set ℂ, IsCompact K ∧ (0 : ℂ) ∉ K ∧
        ∀ g, F₁ g ≠ 0 → Dmin P.k P.r p.T.base.z p.T.base.z' g ⟨P.r, by omega⟩ ∈ K := by
  set c0 := (D.ptMatN h P.r).det with hc0
  have hc0ne : c0 ≠ 0 := det_ptMatN_ne h P.r hh
  have hn : 0 < ‖c0‖ := norm_pos_iff.mpr hc0ne
  let b : ContDiffBump c0 := ⟨‖c0‖ / 4, ‖c0‖ / 2, by positivity, by linarith⟩
  refine ⟨cutD p.T.base b F, cutD_cpt p.T.base b.contDiff hF,
    fun w hcut e Cb hdd ζ => vector_eq_of_cutoff p F h hh b w hcut e Cb hdd ζ,
    fun w e => slice_eq_of_cutoff p F h hh b w e, Metric.closedBall c0 (‖c0‖ / 2), isCompact_closedBall _ _, ?_, ?_⟩
  · intro h0
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at h0
    linarith
  · intro g hg
    have h2 := (cutD_ne hg).2
    have hs : Dmin P.k P.r p.T.base.z p.T.base.z' g ⟨P.r, by omega⟩ ∈ Function.support b := h2
    rw [b.support_eq] at hs
    exact Metric.ball_subset_closedBall hs
end Formalism.FourierDecayAlt.P
