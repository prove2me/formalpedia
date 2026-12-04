-- Prove2me | Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:13:39.218644+00:00
-- url     : https://prove2.me/theorems/28ee51c7-8cac-53f9-8e71-54ec1d1aecd5
-- title:
--   Algebraicity
-- statement:
--   Definitions and structural lemmas for Algebraicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Algebraicity.lean

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField
open scoped nonZeroDivisors
noncomputable section
namespace GroundTheory.Global
namespace Elliptic
variable {K : Type*} [Field K] [NumberField K]
def CMCurve.map (σ : ℂ ≃+* ℂ) (E : CMCurve K) : CMCurve K where
  curve := E.curve.map (σ : ℂ →+* ℂ)
  endIso := ⟨(endMapEquiv σ).symm.trans E.endIso.some⟩
omit [NumberField K] in
theorem CMCurve.map_curve (σ : ℂ ≃+* ℂ) (E : CMCurve K) :
    (E.map σ).curve = E.curve.map (σ : ℂ →+* ℂ) :=
  rfl
def ELL.map (σ : ℂ ≃+* ℂ) : ELL K → ELL K :=
  Quotient.lift (fun E : CMCurve K ↦ (E.map σ).toEll) fun E E' h ↦ by
    obtain ⟨C, hC⟩ := h
    rw [CMCurve.toEll_eq_iff]
    exact ⟨C.map (σ : ℂ →+* ℂ), by
      rw [CMCurve.map_curve, CMCurve.map_curve, map_variableChange, hC]⟩
theorem j_congr {W W' : WeierstrassCurve ℂ} [W.IsElliptic] [W'.IsElliptic] (h : W = W') :
    W.j = W'.j := by
  subst h
  rfl
def ELL.j : ELL K → ℂ :=
  Quotient.lift (fun E : CMCurve K ↦ E.curve.j) fun E E' h ↦ by
    obtain ⟨C, hC⟩ := h
    show E.curve.j = E'.curve.j
    rw [← variableChange_j E.curve C]
    exact j_congr hC
section Quadratic
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
end Quadratic
end Elliptic
end GroundTheory.Global


