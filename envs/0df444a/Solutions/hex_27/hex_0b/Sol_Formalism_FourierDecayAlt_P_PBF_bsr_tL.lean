-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.bsr_tL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:41.233687+00:00
-- url     : https://prove2.me/submissions/fd737627-fe75-421c-9e66-adce6865a38d

import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Theorems.hex_e9.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBF_smoothLev_of_ckOn
import Theorems.hex_3c.hex_df.Thm_Formalism_FourierDecayAlt_P_PBF_mem_level_zero_of_mem_group
import Theorems.hex_30.hex_7c.Thm_Formalism_FourierDecayAlt_P_PBF_tL_zero_fn
import Theorems.hex_81.hex_52.Thm_Formalism_FourierDecayAlt_P_B6_gN_continuous
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0f.hex_6a.Thm_Formalism_FourierDecayAlt_P_transfer_linear_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
open scoped ComplexConjugate ComplexOrder
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) (a b : Fin 2) {F : Mat k r → (Wq →L[ℂ] Wp)}
    (hF : CkOn ⊤ (GV k r) F) {R : ℝ} (hR : BSR R F) : BSR R (tL k r z z' 0 Y a b F) := by
  intro g hg hne
  by_contra hgt
  push Not at hgt
  let D : Set (Mx k r) := {h | R < gN h}
  have hD : IsOpen D := isOpen_lt continuous_const Formalism.FourierDecayAlt.P.B6.gN_continuous
  have h0 : SmoothLev k r 0 D (fun _ : Mx k r => (0 : Wq →L[ℂ] Wp)) :=
    fun _ _ => ⟨Set.univ, 0, isOpen_univ, trivial, contDiffOn_const, fun _ _ _ => rfl⟩
  have hloc := (Formalism.FourierDecayAlt.P.transfer_linear_local (Wq →L[ℂ] Wp) k r z z' 0 D Y a b F _ 1 hD
    (smoothLev_of_ckOn hF D) h0 g ⟨mem_level_zero_of_mem_group hg, hgt⟩).2 (fun x hx => by
      by_contra hx0
      have := hR x hx.1.1 hx0
      exact absurd hx.2 (not_lt.2 this))
  exact hne (hloc.trans (tL_zero_fn z z' Y a b hg))
end Formalism.FourierDecayAlt.P.PBF
