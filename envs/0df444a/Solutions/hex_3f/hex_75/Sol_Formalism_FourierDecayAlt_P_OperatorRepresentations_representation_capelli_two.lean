-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.OperatorRepresentations.representation_capelli_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:30:59.622996+00:00
-- url     : https://prove2.me/submissions/eac159ea-59ae-430a-a134-6004e2ecab1a

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_cb.hex_0d.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ite
import Theorems.hex_79.hex_f0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_sum
import Theorems.hex_4f.hex_ed.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_yV
import Theorems.hex_b8.hex_2f.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_etaV
import Theorems.hex_e8.hex_43.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_qminor
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_70.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_ite
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul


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
open Formalism.FourierDecayAlt.P.OperatorRepresentations
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.OperatorRepresentations
theorem _root_.solution (hD : IsOpen D) (z : Fin (2 * r + k + 1) → ℂ) (u : ℂ) (x ξ : Fin (mdim k r i) → ℂ) :
    Rep (ch2 (EV k r i D E) u (yV k r z i D E) x (etaV k r z i D E) ξ)
      (fun f => chat2L (EH k r) (posL k r i) u (yv k r z i) (fun _ => x) (ybv k r z i) (fun _ => ξ) f) := by
  have h := rep_sum Finset.univ _ _ fun (a : Fin (mdim k r i)) _ => rep_sum Finset.univ _ _
    fun (a' : Fin (mdim k r i)) _ => rep_sum Finset.univ _ _ fun (b : Fin (mdim k r i)) _ =>
    rep_sum Finset.univ _ _ fun (b' : Fin (mdim k r i)) _ =>
      ((((((rep_etaV (E := E) hD z a).smul (ξ a')).sub ((rep_etaV hD z a').smul (ξ a))).mul
        (((rep_yV hD z b).smul (x b')).sub ((rep_yV hD z b').smul (x b)))).mul
          (rep_qminor hD (skip2 a a') (skip2 b b') u)).smul
            ((-1 : ℂ) ^ ((a : ℕ) + (a' : ℕ) + (b : ℕ) + (b' : ℕ)))).ite (a < a' ∧ b < b')
  refine Eq.mp (congrArg (Rep _) ?_) h
  funext f g
  simp only [chat2L, mulF]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun b' _ => ?_
  split_ifs
  · module
  · rfl
end Formalism.FourierDecayAlt.P.OperatorRepresentations
