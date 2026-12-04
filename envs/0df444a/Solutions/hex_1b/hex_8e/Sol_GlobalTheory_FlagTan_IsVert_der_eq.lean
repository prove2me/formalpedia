-- Prove2me | solution 1 for GlobalTheory.FlagTan.IsVert.der_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:09.105277+00:00
-- url     : https://prove2.me/submissions/0620e540-6cac-4139-b2e9-4784846ab2d9

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Theorems.hex_d0.hex_48.Thm_GlobalTheory_FlagTan_isDef_const
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_FlagTan_IsDef_der_shift_frame
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
import Theorems.hex_e6.hex_e0.Thm_GlobalTheory_FlagTan_val_frMap
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open TrivSqZeroExt hiding map lift
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open DeRham Cris
variable {K : Type} [Field K] [Algebra c.F K] {K₀ : Type} [CommRing K₀] [Algebra c.F K₀]
namespace GlobalTheory.FlagTan
namespace IsVert
theorem _root_.solution {y : FrPt Xo c K} {v : VIx Dw → FrPt Xo c (DualNumber K)}
    (hv : ∀ k : VIx Dw, IsVert y (Pi.single k.toF (1 : K)) (v k)) {N : FIx Dw → K}
    {w : FrPt Xo c (DualNumber K)} (h : IsVert y N w) (φ : K₀ →ₐ[c.F] K) (e : Ix Dw → ℤ) :
    ∃ a : K, ∀ s ∈ secK Xo c K₀ e, der φ w s = ∑ k : VIx Dw, N k.toF * der φ (v k) s + a * val φ y s := by
  obtain ⟨y₀, h₀, h⟩ := h
  obtain ⟨a, ha⟩ := (isDef_const h₀).der_shift_frame hv h φ e
  refine ⟨a, fun s hs => ?_⟩
  have : der φ y₀ s = 0 := by rw [der, val_frMap hs (φ := φ) (fun _ => rfl) h₀]; rfl
  rw [ha s hs, this, zero_add]
end IsVert
end GlobalTheory.FlagTan
