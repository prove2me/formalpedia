-- Prove2me | solution 1 for GlobalTheory.LinkRel.mem_of_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:33:26.950288+00:00
-- url     : https://prove2.me/submissions/1a556616-da09-4a9a-997f-03abaf9aa7ae

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_b0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsLawOfOfMatch
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosIdSt
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPref
import Theorems.hex_be.hex_83.Thm_GlobalTheory_LinkRel_aug_surj
import Theorems.hex_81.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Chart_aug_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun GlobalTheory.FrameBiextId
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LinkRel
variable {V : Type} [CommRing V]
namespace GlobalTheory.LinkRel
theorem _root_.solution {G : Over (Sp V)} [GrpObj G] {κ : Type} {m : ℕ} (p : overAt (𝟙 (Sp V)) (Jet V κ m) ⟶ G)
    (hp : Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetAug : Jet V κ m →ₐ[V] V) ≫ p = 1) (U : G.left.Opens)
    (hU : ⊤ ≤ η[G].left ⁻¹ᵁ U) (y : Sp (Jet V κ m)) : p.left y ∈ U := by
  obtain ⟨y₀, rfl⟩ := aug_surj m y
  have e : spMap ((jetAug : Jet V κ m →ₐ[V] V) : Jet V κ m →+* V) ≫ p.left =
      (toUnit (overAt (𝟙 (Sp V)) V)).left ≫ η[G].left := congrArg (fun q => q.left) hp
  have h : ((toUnit (overAt (𝟙 (Sp V)) V)).left ≫ η[G].left) y₀ ∈ U := hU trivial
  rw [← e] at h
  exact h
end GlobalTheory.LinkRel
