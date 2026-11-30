-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.relation_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:24.439687+00:00
-- url     : https://prove2.me/submissions/eeb5945b-96a6-4de5-90e6-c6c53853376e

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_cb.hex_0d.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ite
import Theorems.hex_3f.hex_47.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_EV
import Theorems.hex_4f.hex_ed.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_yV
import Theorems.hex_b8.hex_2f.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_etaV
import Theorems.hex_70.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_ite
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_2e.hex_71.Thm_Formalism_FourierDecayAlt_P_generator_gl_level
import Theorems.hex_40.hex_66.Thm_Formalism_FourierDecayAlt_P_twisted_leibniz_rule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.BridgeRel := by
  intro E _ _ k r z i D hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d
    refine (((OperatorRepresentations.rep_EV hD a b).mul (OperatorRepresentations.rep_EV hD c d)).sub ((OperatorRepresentations.rep_EV hD c d).mul (OperatorRepresentations.rep_EV hD a b))).ext
      (((OperatorRepresentations.rep_EV hD a d).ite (b = c)).sub ((OperatorRepresentations.rep_EV hD c b).ite (d = a))) fun φ g hg => ?_
    exact generator_gl_level E k r i D a b c d φ.1 hD φ.2.1 g hg
  · intro a b c
    refine (((OperatorRepresentations.rep_EV hD a b).mul (OperatorRepresentations.rep_yV hD z c)).sub ((OperatorRepresentations.rep_yV hD z c).mul (OperatorRepresentations.rep_EV hD a b))).ext
      ((OperatorRepresentations.rep_yV hD z b).neg.ite (a = c)) fun φ g hg => ?_
    have h := (twisted_leibniz_rule E k r z i D a b c φ.1 hD φ.2.1 g hg).1
    show EH k r (posL k r i a) (posL k r i b) (fun x => yv k r z i x c • φ.1 x) g -
      yv k r z i g c • EH k r (posL k r i a) (posL k r i b) φ.1 g = if a = c then -(yv k r z i g b • φ.1 g) else 0
    rw [h]
    split_ifs <;> simp
  · intro a b c
    refine (((OperatorRepresentations.rep_EV hD a b).mul (OperatorRepresentations.rep_etaV hD z c)).sub
      ((OperatorRepresentations.rep_etaV hD z c).mul (OperatorRepresentations.rep_EV hD a b))).ext ((OperatorRepresentations.rep_etaV hD z a).ite (b = c)) fun φ g hg => ?_
    have h := (twisted_leibniz_rule E k r z i D a b c φ.1 hD φ.2.1 g hg).2
    show EH k r (posL k r i a) (posL k r i b) (fun x => ybv k r z i x c • φ.1 x) g -
      ybv k r z i g c • EH k r (posL k r i a) (posL k r i b) φ.1 g = if b = c then ybv k r z i g a • φ.1 g else 0
    rw [h]
    split_ifs <;> simp
  · intro a b
    exact ((OperatorRepresentations.rep_yV hD z a).mul (OperatorRepresentations.rep_yV hD z b)).ext ((OperatorRepresentations.rep_yV hD z b).mul (OperatorRepresentations.rep_yV hD z a))
      fun φ g _ => smul_comm _ _ _
  · intro a b
    exact ((OperatorRepresentations.rep_etaV hD z a).mul (OperatorRepresentations.rep_etaV hD z b)).ext ((OperatorRepresentations.rep_etaV hD z b).mul (OperatorRepresentations.rep_etaV hD z a))
      fun φ g _ => smul_comm _ _ _
  · intro a b
    exact ((OperatorRepresentations.rep_yV hD z a).mul (OperatorRepresentations.rep_etaV hD z b)).ext ((OperatorRepresentations.rep_etaV hD z b).mul (OperatorRepresentations.rep_yV hD z a))
      fun φ g _ => smul_comm _ _ _
end Formalism.FourierDecayAlt.P
