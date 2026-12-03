-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.model_Pj_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:04:21.194527+00:00
-- url     : https://prove2.me/submissions/cbf34fba-619d-4154-b121-a4cdd9822401

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6c.hex_37.Thm_Formalism_FourierDecayAlt_P_model_nontrivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (ρ : M.Ty P) : Pj (M.kap P) ρ ≠ 0 := by
  have hnt : Nontrivial (M.A P) := (Formalism.FourierDecayAlt.P.model_nontrivial P).1
  have hPr : Nontrivial (M.Pr P.r) := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
    exact hxy (Matrix.ext fun i j => Subsingleton.elim _ _)
  intro h0
  haveI := hPr
  have e := congrFun (congrFun h0 ρ) ρ
  have e1 : (Pj (M.kap P) ρ) ρ ρ = 1 := by simp [Pj, dl, M.kap]
  rw [e1] at e
  exact one_ne_zero e
end Formalism.FourierDecayAlt.P.NFx4.SX
