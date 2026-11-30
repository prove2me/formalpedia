-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC.deriv_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:43:49.083896+00:00
-- url     : https://prove2.me/submissions/016356fa-ce0c-44b5-b94b-fd6f27bda369

import Definitions.hex_60.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfA
import Definitions.hex_f2.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfC
import Theorems.hex_82.hex_9a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoC_eval_Hom_comp_1ded22bf355f
import Theorems.hex_8f.hex_3f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_hasFDerivAt_eval__a86f7ea82372
import Theorems.hex_e0.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_map_xTerm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
noncomputable section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ιB : Type} [Fintype ιB]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC
theorem _root_.solution (φ : Ω →+* ℂ) {y : ιB → Ω} {a : Ω} (P : Polynomial (MvPolynomial ιB K))
    (hP' : (Polynomial.derivative P).eval₂ (aeval y : MvPolynomial ιB K →ₐ[K] Ω).toRingHom a ≠ 0)
    {h : V → ιB → ℂ} {g : V → ℂ} {Dh : ιB → V →L[ℂ] ℂ} {Dg : V →L[ℂ] ℂ}
    (hh : ∀ b, HasFDerivAt (fun z => h z b) (Dh b) 0) (hg : HasFDerivAt g Dg 0)
    (h0 : h 0 = φ ∘ y) (g0 : g 0 = φ a)
    (hrel : ∀ᶠ z in 𝓝 (0 : V), P.eval₂ (eval₂Hom (φ.comp (algebraMap K Ω)) (h z)) (g z) = 0) :
    Dg = ∑ b, φ (coef y a P b) • Dh b := by
  set σ := φ.comp (algebraMap K Ω)
  have hd := hasFDerivAt_eval₂ σ P hh hg
  have hz : HasFDerivAt (fun z => P.eval₂ (eval₂Hom σ (h z)) (g z)) (0 : V →L[ℂ] ℂ) 0 :=
    (hasFDerivAt_const (0 : ℂ) (0 : V)).congr_of_eventuallyEq (hrel.mono fun z hz => hz)
  have heq := hd.unique hz
  rw [h0, g0, eval₂Hom_comp] at heq
  simp only [← Polynomial.hom_eval₂, ← map_xTerm] at heq
  set E := (Polynomial.derivative P).eval₂ (aeval y : MvPolynomial ιB K →ₐ[K] Ω).toRingHom a
  have hE : φ E ≠ 0 := (map_ne_zero φ).mpr hP'
  apply smul_right_injective (V →L[ℂ] ℂ) hE
  simp only
  rw [eq_neg_of_add_eq_zero_left heq, Finset.smul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, coef, map_div₀, map_neg, mul_div_cancel₀ _ hE, neg_smul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC
