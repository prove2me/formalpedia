-- Prove2me | solution 1 for GlobalTheory.FlagTan.KSIso.existsUnique_isWedgeVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:38:27.45258+00:00
-- url     : https://prove2.me/submissions/a5e49171-29a1-4c58-aa52-ed9de55609ba

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Theorems.hex_1f.hex_83.Thm_GlobalTheory_FlagTan_KSIso_exists_isTanFrame
import Theorems.hex_9e.hex_9b.Thm_GlobalTheory_FlagTan_wedge_comp
import Theorems.hex_28.hex_93.Thm_GlobalTheory_FlagTan_KSIso_wedge_jac_eq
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
variable {K : Type} [Field K] [Algebra c.F K] {K₀ : Type} [CommRing K₀] [Algebra c.F K₀] {ι : Type} [Fintype ι]
variable {Φ : Finset (E →+* ℂ)}
variable (Φ)
variable {Φ}
namespace GlobalTheory.FlagTan
namespace KSIso
theorem _root_.solution {y : FrPt Xo c K} (h : KSIso Φ y) (o : ι ≃ TIx Dw Φ) (φ : K₀ →ₐ[c.F] K)
    {e : Ix Dw → ℤ} {s : ι → RulK Xo c K₀} (hs : ∀ i, s i ∈ secK Xo c K₀ e) (h0 : ∀ i, val φ y (s i) = 0) :
    ∃! d, IsWedgeVal Φ o φ y s d := by
  obtain ⟨v, hv⟩ := h.exists_isTanFrame
  refine ⟨_, ⟨h0, v, hv, rfl⟩, ?_⟩
  rintro _ ⟨-, w, hw, rfl⟩
  rw [wedge_comp, wedge_comp]
  exact (h.wedge_jac_eq hv hw φ fun _ => hs _).1 fun _ => h0 _
end KSIso
end GlobalTheory.FlagTan
