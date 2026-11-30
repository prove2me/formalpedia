-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.trace_integral_of_codifferent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:00:07.714832+00:00
-- url     : https://prove2.me/submissions/b1a52803-9b00-4006-9164-2b320d9bc5b1

import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
import Definitions.hex_14.hex_5c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_TraceIntegralOfCodifferent
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl
theorem _root_.solution {z : E} (hz : ∀ δ ∈ differentIdeal ℤ (𝓞 E), ∃ b : 𝓞 E, (δ : E) * z = b) (c : 𝓞 E) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ E (z * (c : E)) := by
  have hne : (differentIdeal ℤ (𝓞 E) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) ≠ 0 := by
    rw [coeIdeal_differentIdeal ℤ ℚ]
    exact inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 E)) E) _ _ _))
  have hinv : z ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff hne]
    intro y hy
    obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
    obtain ⟨b, hb⟩ := hz δ hδ
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨b, by rw [mul_comm]; exact hb.symm⟩
  rw [coeIdeal_differentIdeal ℤ ℚ, inv_inv] at hinv
  rw [FractionalIdeal.mem_dual (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 E)) E) _ _ _)] at hinv
  obtain ⟨n, hn⟩ := hinv (c : E) ((FractionalIdeal.mem_one_iff _).2 ⟨c, rfl⟩)
  exact ⟨n, by rw [← Algebra.traceForm_apply, ← hn]; simp⟩
end GlobalTheory.CompanionTheory.Ar.Fl
