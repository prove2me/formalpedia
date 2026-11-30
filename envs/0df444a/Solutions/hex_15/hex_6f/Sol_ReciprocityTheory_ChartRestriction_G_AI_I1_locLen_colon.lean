-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.locLen_colon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:55.00172+00:00
-- url     : https://prove2.me/submissions/19779f8f-d18d-4aed-b970-e263812a9549

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
import Theorems.hex_56.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_colonMul_injective
import Theorems.hex_b6.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_colonMul_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable {R : Type*} [CommRing R]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (I : Ideal R) (g : R) (p : PrimeSpectrum R) :
    locLen (R ⧸ I) p = locLen (R ⧸ I.colon {g}) p + locLen (R ⧸ (I ⊔ Ideal.span {g})) p := by
  unfold locLen
  refine Module.length_eq_add_of_exact
    (LocalizedModule.map p.asIdeal.primeCompl (colonMul I g))
    (LocalizedModule.map p.asIdeal.primeCompl
      (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {g}))) ?_ ?_ ?_
  · apply LocalizedModule.map_injective
    exact colonMul_injective I g
  · apply LocalizedModule.map_surjective
    intro y
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  · apply LocalizedModule.map_exact
    exact colonMul_exact I g
end ReciprocityTheory.ChartRestriction.G.AI.I1
