-- Prove2me | solution 1 for GlobalTheory.T.hermitian_norm_section_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:26:36.215233+00:00
-- url     : https://prove2.me/submissions/80ba45ca-0a06-4954-9424-ea290d48aefa

import Mathlib
import Definitions.hex_f5.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianNormSectionValue
import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_50.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianNormSectionValueStatement
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EvalPt_norm_evC_of_forms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] [Nonempty K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, J k) → ℂ) (A : HermLine J) (c₀ : Ω) (C : ℝ) (g h : MRing J) (dg dh : K → ℕ), IsCptGen ξ → CoordsAt ξ y z w → (∀ (cc : (k : K) → J k) (u : ℂ), (∀ k, w ⟨k, cc k⟩ ≠ 0) → ValAt ξ z (c₀ / ∏ k, y ⟨k, cc k⟩ ^ A.a k) u → ‖u‖ * ∏ k, ‖w ⟨k, cc k⟩‖ ^ A.a k = C * A.h w) → IsMultiHomog g dg → IsMultiHomog h dh → (∀ k, (dg k : ℤ) - dh k = A.a k) → aeval y g = c₀ * aeval y h → evC w h ≠ 0 → ‖evC w g‖ = C * A.h w * ‖evC w h‖ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.EvalPt.norm_evC_of_forms | exact GlobalTheory.CompanionTheory.Ar.Flat.EvalPt.norm_evC_of_forms | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.EvalPt.norm_evC_of_forms <;> assumption)
end _root_.GlobalTheory.T
