-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.SecLow.aeval_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:51:16.720909+00:00
-- url     : https://prove2.me/submissions/b7892331-b879-434e-8ab2-7cfbb9dffd5c

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Theorems.hex_26.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_scaled_homog
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Ht.SecLow
theorem _root_.solution {F : Type} [Field F] (v : (Σ k, ι k) → F) (c : ∀ k, ι k) {G : MRing ι} {d : K → ℕ}
    (hG : IsMultiHomog G d) :
    aeval (fun p : Σ k, ι k => v p / v ⟨p.1, c p.1⟩) G = aeval v G * ∏ k, (v ⟨k, c k⟩)⁻¹ ^ d k := by
  simpa only [div_eq_mul_inv] using aeval_scaled_homog v (fun k => (v ⟨k, c k⟩)⁻¹) hG
end GlobalTheory.CompanionTheory.Ar.Ht.SecLow
