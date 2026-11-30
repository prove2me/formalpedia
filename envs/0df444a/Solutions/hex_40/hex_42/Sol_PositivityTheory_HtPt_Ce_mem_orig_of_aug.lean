-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.mem_orig_of_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:11.65169+00:00
-- url     : https://prove2.me/submissions/b0c4145b-80c6-4eda-8d72-dee7c763004f

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Theorems.hex_29.hex_e8.Thm_PositivityTheory_HtPt_Ce_aug_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {k : Type} [CommRing k]
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution {κ : Type} {m : ℕ} {P : MvPolynomial κ k}
    (h : (jetAug : Jet k κ m →ₐ[k] k) (Ideal.Quotient.mk _ P) = 0) : P ∈ orig k κ := by
  rw [aug_mk] at h
  simpa [h] using sub_const_mem_orig P
end PositivityTheory.HtPt.Ce
