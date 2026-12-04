-- Prove2me | Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:10:54.245363+00:00
-- url     : https://prove2.me/theorems/b67d539f-9702-59a4-90f1-25ec70866478
-- title:
--   Continuous At Det Root One
-- statement:
--   Definitions and structural lemmas for Continuous At Det Root One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Theorems.hex_24.hex_41.Thm_GlobalTheory_SqIntSU_norm_det_umat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar unitScalar)
noncomputable section
namespace GlobalTheory.ExtCharCont
open GlobalTheory.ExtChar Polynomial
variable {n : ℕ} (ε : Fin n → Bool)
theorem umat_mul' (a b : UJ ε) : umat (a * b) = umat a * umat b := rfl
def locRoot (s y : UJ ε) : Circle := detRoot ε s * detRoot ε (s⁻¹ * y)
variable [NeZero n]
theorem locRoot_pow (s y : UJ ε) : ((locRoot ε s y : Circle) : ℂ) ^ n = (umat y).det := by
  rw [locRoot, Circle.coe_mul, mul_pow, detRoot_pow ε (NeZero.ne n), detRoot_pow ε (NeZero.ne n),
    ← Matrix.det_mul, ← umat_mul', mul_inv_cancel_left]
def locPart (s y : UJ ε) : SUJ ε :=
  ⟨unitScalar ε (locRoot ε s y)⁻¹ * y, by
    show (umat (unitScalar ε (locRoot ε s y)⁻¹ * y)).det = 1
    rw [det_unitScalar_mul, Circle.coe_inv, inv_pow, locRoot_pow, inv_mul_cancel₀]
    intro h0
    have := GlobalTheory.SqIntSU.norm_det_umat ε y
    rw [h0, norm_zero] at this
    exact zero_ne_one this⟩
end GlobalTheory.ExtCharCont
end


