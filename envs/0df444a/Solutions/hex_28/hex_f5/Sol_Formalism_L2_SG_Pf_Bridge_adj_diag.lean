-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.adj_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:12:55.895044+00:00
-- url     : https://prove2.me/submissions/30c7a903-4d00-4093-876d-abf7798e0acf

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution {m : ℕ} (d : Fin m → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d).adjugate = Matrix.diagonal (fun i => (∏ j, d j) / d i) := by
  have hdet : (Matrix.diagonal d).det = ∏ j, d j := Matrix.det_diagonal
  have hP : (∏ j, d j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hd j)
  have hU : IsUnit (Matrix.diagonal d).det := by rw [hdet]; exact hP.isUnit
  have h1 : Matrix.diagonal d * Matrix.diagonal (fun i => (∏ j, d j) / d i) =
      (Matrix.diagonal d).det • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, hdet, Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    field_simp [hd i]
  have h2 := Matrix.mul_adjugate (Matrix.diagonal d)
  calc (Matrix.diagonal d).adjugate
      = (Matrix.diagonal d)⁻¹ * (Matrix.diagonal d * (Matrix.diagonal d).adjugate) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
    _ = (Matrix.diagonal d)⁻¹ * (Matrix.diagonal d * Matrix.diagonal (fun i => (∏ j, d j) / d i)) := by
        rw [h2, h1]
    _ = Matrix.diagonal (fun i => (∏ j, d j) / d i) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
end Formalism.L2.SG.Pf.Bridge
