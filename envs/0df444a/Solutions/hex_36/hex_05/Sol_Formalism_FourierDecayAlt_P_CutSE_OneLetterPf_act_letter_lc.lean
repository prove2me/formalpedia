-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.act_letter_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:22:55.507714+00:00
-- url     : https://prove2.me/submissions/1be23a97-0b71-400c-abda-c85aa2c8cf1a

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_06.hex_bc.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_ivlet_plus_0
import Theorems.hex_ab.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_ivlet_plus_1
import Theorems.hex_cd.hex_c9.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_vlet_plus_0
import Theorems.hex_86.hex_35.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_vlet_plus_1
import Theorems.hex_fe.hex_ba.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_ivlet_minus_0
import Theorems.hex_6c.hex_67.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_ivlet_minus_1
import Theorems.hex_77.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_vlet_minus_0
import Theorems.hex_47.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_vlet_minus_1
import Theorems.hex_bc.hex_37.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_split_y
import Theorems.hex_35.hex_d5.Thm_Formalism_FourierDecayAlt_P5_HerC_op_lc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
theorem _root_.solution (X : ActualOps k r z z' π π') (L : R.LevelData (Pr (RadSp k r z z' π π')) r)
    (hAL : IsActualLevel X L) (l : Fin r) (le : Letter ℂ S) (u : Ix S → RadSp k r z z' π π')
    (hu : ∀ b, u b ∈ lcSub k r z z' π π') (y : Ix S) :
    act (ivlet (site L l) le) u y ∈ lcSub k r z z' π π' ∧ act (vlet (site L l) le) u y ∈ lcSub k r z z' π π' := by
  have hop := op_lc X l
  obtain ⟨y0, hy0, h | h⟩ := split_y le.intersection_update_fsHerm_neg_one y <;> rw [h] <;> cases hp : le.plus
  · rw [ivlet_minus_0 X L hAL l le hp u y0 hy0, vlet_minus_0 X L hAL l le hp u y0 hy0]
    exact ⟨neg_mem (hop _ _ (hu _)), sub_mem (sub_mem (Submodule.smul_mem _ _ (hu _)) (hop _ _ (hu _)))
      (hop _ _ (hu _))⟩
  · rw [ivlet_plus_0 X L hAL l le hp u y0 hy0, vlet_plus_0 X L hAL l le hp u y0 hy0]
    exact ⟨neg_mem (hop _ _ (hu _)), sub_mem (add_mem (Submodule.smul_mem _ _ (hu _)) (hop _ _ (hu _)))
      (hop _ _ (hu _))⟩
  · rw [ivlet_minus_1 X L hAL l le hp u y0 hy0, vlet_minus_1 X L hAL l le hp u y0 hy0]
    exact ⟨add_mem (add_mem (hop _ _ (hu _)) (Submodule.smul_mem _ _ (hu _))) (hop _ _ (hu _)), hop _ _ (hu _)⟩
  · rw [ivlet_plus_1 X L hAL l le hp u y0 hy0, vlet_plus_1 X L hAL l le hp u y0 hy0]
    exact ⟨sub_mem (add_mem (hop _ _ (hu _)) (Submodule.smul_mem _ _ (hu _))) (hop _ _ (hu _)), hop _ _ (hu _)⟩
end Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
