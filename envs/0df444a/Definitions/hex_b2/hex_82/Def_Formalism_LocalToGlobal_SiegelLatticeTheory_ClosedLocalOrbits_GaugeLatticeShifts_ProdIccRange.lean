-- Prove2me | Definitions.hex_b2.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:45:23.387362+00:00
-- url     : https://prove2.me/theorems/b2821d72-0fc6-575c-9530-8086d2346dce
-- title:
--   Prod Icc Range
-- statement:
--   Definitions and structural lemmas for Prod Icc Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ProdIccRange.lean

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
open Formalism.L2.SG.RealObj
def lam (r : ℕ) (sc : ℝ) (a : Fin r) : ℂ := (((sc : ℂ) ^ (r - a.1))⁻¹) ^ 2
def lamW (r k : ℕ) (sc : ℝ) : ℝ := ∏ a : Fin r, ‖lam r sc a‖ ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 2))
def Gi (r k : ℕ) (T T' : ℝ) (F : (Fin (r + 1) → ℂ) → ℝ≥0∞) : (Fin (r + 1) → ℂ) → ℝ≥0∞ :=
  (GoodLoc (r := r) T T').indicator fun c => ENNReal.ofReal (wtLoc k T T' c) * F c
def nrm (r : ℕ) (sc : ℝ) : ℝ := Complex.normSq (∏ a, lam r sc a)
theorem lam_ne {r : ℕ} {sc : ℝ} (hsc : 0 < sc) (a : Fin r) : lam r sc a ≠ 0 := by
  unfold lam
  exact pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hsc.ne')))
def Lsc (r : ℕ) (sc : ℝ) (hsc : 0 < sc) : (Fin r → ℂ) ≃ᵐ (Fin r → ℂ) where
  toFun v a := lam r sc a * v a
  invFun v a := (lam r sc a)⁻¹ * v a
  left_inv v := funext fun a => inv_mul_cancel_left₀ (lam_ne hsc a) (v a)
  right_inv v := funext fun a => mul_inv_cancel_left₀ (lam_ne hsc a) (v a)
  measurable_toFun := by
    show Measurable fun v : Fin r → ℂ => fun a => lam r sc a * v a
    fun_prop
  measurable_invFun := by
    show Measurable fun v : Fin r → ℂ => fun a => (lam r sc a)⁻¹ * v a
    fun_prop
def Phe (r : ℕ) (sc : ℝ) (hsc : 0 < sc) : ((Fin r → ℂ) × ℂ) ≃ᵐ (Fin (r + 1) → ℂ) :=
  ((MeasurableEquiv.prodCongr (Lsc r sc hsc) (MeasurableEquiv.refl ℂ)).trans MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) (Fin.last r)).symm
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj CoordinateScalingProducts
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL


