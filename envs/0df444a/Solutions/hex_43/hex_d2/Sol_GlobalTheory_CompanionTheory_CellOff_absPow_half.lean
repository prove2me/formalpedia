-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.absPow_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:06.329831+00:00
-- url     : https://prove2.me/submissions/e78865aa-c633-40b8-8ba7-740a43a1b6e2

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : ℕ}
namespace GlobalTheory.CompanionTheory.CellOff
theorem _root_.solution (s : kˣ) (z : ℤ) (n : ℕ) :
    absPow k ((z : ℂ) / 2) (s ^ n) = (absPow k (1 / 2) s) ^ (z * n) := by
  apply Units.ext
  have hv : ∀ (t : ℂ) (y : kˣ), ((absPow k t y : ℂˣ) : ℂ) = ((GlobalTheory.SplitWeil.nabs k y : ℝ) : ℂ) ^ t :=
    fun _ _ => rfl
  have hr : 0 ≤ GlobalTheory.SplitWeil.nabs k s := NNReal.coe_nonneg _
  have hpow : GlobalTheory.SplitWeil.nabs k (s ^ n) = GlobalTheory.SplitWeil.nabs k s ^ n := by
    show ((MeasureTheory.distribHaarChar k (s ^ n) : NNReal) : ℝ) =
      ((MeasureTheory.distribHaarChar k s : NNReal) : ℝ) ^ n
    rw [map_pow, NNReal.coe_pow]
  rw [Units.val_zpow_eq_zpow_val, hv, hv, hpow]
  have e1 : ((z : ℂ) / 2) = (((z : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, ← Complex.ofReal_cpow (pow_nonneg hr n), ← Complex.ofReal_cpow hr, ← Complex.ofReal_zpow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_intCast, ← Real.rpow_mul hr]
  congr 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.CellOff
