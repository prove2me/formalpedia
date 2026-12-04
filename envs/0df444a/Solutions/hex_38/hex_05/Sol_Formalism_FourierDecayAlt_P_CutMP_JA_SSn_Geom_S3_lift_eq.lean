-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3.lift_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:10:58.222574+00:00
-- url     : https://prove2.me/submissions/2f47dcc0-b53b-49bf-8f51-20644b7edeea

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
import Theorems.hex_41.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_fv_mem
import Theorems.hex_a8.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_X_le
import Theorems.hex_43.hex_21.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_lift_unique__22ff9f98e5f8
import Theorems.hex_e4.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_N_wb_X
import Theorems.hex_6e.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_N_Fsp
import Theorems.hex_01.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_UW_Fsp
import Theorems.hex_3d.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_N_orth
import Theorems.hex_b3.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_UW_orth
import Theorems.hex_5f.hex_cb.Thm_PI_UnitaryGroupMassFormula_GsFr_Lm_mulVec
import Theorems.hex_28.hex_1f.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_l
import Theorems.hex_b7.hex_b0.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_orth
import Theorems.hex_18.hex_df.Thm_PI_UnitaryGroupMassFormula_GsFr_uw_inWb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    {n h n' h' g y : B.Mat k r} (hn : n ∈ Nset k r) (hh : h ∈ UWset k r z) (hn' : n' ∈ Nset k r)
    (hh' : h' ∈ UWset k r z') (hd : (Zhat k r z z' g).det ≠ 0) (hdy : (Zhat k r z z' y).det ≠ 0)
    (he : g * (n' * h') = n * h * y) {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) :
    Lm k r z z' g *ᵥ (h' *ᵥ w) = n' *ᵥ (h' *ᵥ (Lm k r z z' y *ᵥ w)) := by
  have hsum : ∀ (M : B.Mat k r) (u : Fin (2 * r + k + 1) → ℂ), Lm k r z z' M *ᵥ u - u ∈ Fsp k r z' := by
    intro M u
    rw [Lm_mulVec, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (fv_mem z' c)
  have e1 := hsum g (h' *ᵥ w)
  have e2 : n' *ᵥ (h' *ᵥ (Lm k r z z' y *ᵥ w)) - h' *ᵥ w ∈ Fsp k r z' := by
    have e3 : n' *ᵥ (h' *ᵥ (Lm k r z z' y *ᵥ w)) - h' *ᵥ w =
        n' *ᵥ (h' *ᵥ (Lm k r z z' y *ᵥ w - w)) + (n' *ᵥ (h' *ᵥ w) - h' *ᵥ w) := by
      rw [mulVec_sub, mulVec_sub]; abel
    rw [e3]
    refine Submodule.add_mem _ ?_ (X_le z' (N_wb_X hn' (uw_inWb hz'.1 hh' hw)))
    rw [UW_Fsp hh' (hsum y w)]
    exact N_Fsp hz' hn' (hsum y w)
  have hD : Lm k r z z' g *ᵥ (h' *ᵥ w) - n' *ᵥ (h' *ᵥ (Lm k r z z' y *ᵥ w)) ∈ Fsp k r z' := by
    have : Lm k r z z' g *ᵥ (h' *ᵥ w) - n' *ᵥ (h' *ᵥ (Lm k r z z' y *ᵥ w)) =
        (Lm k r z z' g *ᵥ (h' *ᵥ w) - h' *ᵥ w) - (n' *ᵥ (h' *ᵥ (Lm k r z z' y *ᵥ w)) - h' *ᵥ w) := by abel
    rw [this]; exact Submodule.sub_mem _ e1 e2
  have hg2 : ∀ x : Fin (2 * r + k + 1) → ℂ, g *ᵥ (n' *ᵥ (h' *ᵥ x)) = n *ᵥ (h *ᵥ (y *ᵥ x)) := by
    intro x
    rw [mulVec_mulVec _ n' h', mulVec_mulVec, he, ← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (lift_unique' hd hD fun a => ?_)
  rw [mulVec_sub, hm_sub_l, lift_orth hd, hg2, N_orth hz hn (UW_orth hh (lift_orth hdy w)) a, sub_zero]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
