-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.latStep_lvl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:11:41.06955+00:00
-- url     : https://prove2.me/submissions/ec1d6aac-f6ae-4cd3-9445-c02e7d82e4be

import Mathlib
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_7a.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApproxFinal
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Definitions.hex_db.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStepPf
import Theorems.hex_b5.hex_a9.Thm_Formalism_L2_SG_Pf_Unip_inPat_mono
import Theorems.hex_2c.hex_e1.Thm_Formalism_L2_SG_TermOp_Vanish_ratApprox_holds
import Theorems.hex_6e.hex_19.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_gr_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.Unip Formalism.L2.SG.TermOp.Vanish
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution {D : D7} (X : HidaSetting D) (tY : ℕ) (htY : 0 < tY) (k : ℕ) :
    ∃ C : ℝ, ∀ P : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ,
      (∀ v, InPat (lvk X) (k + 1) (P v)) → (∀ v, (P v)ᴴ * JBv X v = -(JBv X v * P v)) →
      ∃ Y : Matrix (Kap X) (Kap X) X.B.I.E, InPat (lvk X) (k + 1) Y ∧ Yᴴ * JB X = -(JB X * Y) ∧ IntDiv tY Y ∧
        ∀ v i j, ‖(P v - Y.map (X.B.I.φ v)) i j‖ ≤ C := by
  obtain ⟨C, hC⟩ := ratApprox_holds D X 1 (Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J).one_mem (k + 1) (by omega) tY htY
  have hG1 : Gr X (↑(1 : GL (Fin X.B.I.n) X.B.I.E) : Matrix _ _ _) = 1 := by
    rw [Units.val_one]; exact rcm_gr_one X
  have hG1' : Gr X (↑(1 : GL (Fin X.B.I.n) X.B.I.E)⁻¹ : Matrix _ _ _) = 1 := by
    rw [inv_one]; exact hG1
  refine ⟨C, fun P hPk hPs => ?_⟩
  obtain ⟨Y, hYk, -, hYs, ⟨A, hA⟩, hYC⟩ := hC P fun v => ⟨hPk v, by
    rw [hG1, hG1', Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]
    exact inPat_mono (by omega) (hPk v), hPs v⟩
  refine ⟨Y, hYk, hYs, ⟨A.map (fun a => (a : X.B.I.E)), fun i j => RingOfIntegers.isIntegral_coe (A i j), hA⟩,
    fun v i j => ?_⟩
  have := hYC v i j
  rw [Matrix.sub_apply] at this ⊢
  rwa [norm_sub_rev]
end Formalism.L2.SG.Pf.UnipB
