-- Prove2me | solution 1 for GlobalTheory.Toroidal.surjective_jQ_of_dim_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:48:52.322767+00:00
-- url     : https://prove2.me/submissions/5e208f0e-6149-4b23-a1d5-c7e7dc1fa02a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_18.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_TrFormBaseChangeNondegenerate
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O]
  {β : O →+* c.F}
namespace GlobalTheory.Toroidal
theorem _root_.solution (Y : Model Xo c β) (h : D.dim = 0) : Function.Surjective Y.jQ := by
  have hs := Xo.smooth
  rw [h] at hs
  have : Etale Xo.s := (Etale.iff_smoothOfRelativeDimension_zero _).2 hs
  have : QuasiCompact Xo.s := by
    obtain ⟨N, i, _, _, e⟩ := Xo.qproj
    have := isProper_str (KA l) N
    rw [← e]
    infer_instance
  have : LocallyQuasiFinite Xo.s := by
    refine ⟨fun {U} hU {V} hV e => ?_⟩
    have h₁ := Xo.s.formallyUnramified_appLE hU hV e
    have h₂ := Xo.s.finiteType_appLE hU hV e
    algebraize [(Xo.s.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  have : IsFinite Xo.s := IsFinite.of_locallyQuasiFinite _
  have := isProper_genStr Y
  have : IsProper (Y.jQ ≫ genStr Y) := by rw [Y.jQ_over]; infer_instance
  have : IsProper Y.jQ := IsProper.of_comp Y.jQ (genStr Y)
  exact Set.range_eq_univ.1 (Y.jQ.isClosedMap.isClosed_range.closure_eq.symm.trans Y.jQ_dense.closure_eq)
end GlobalTheory.Toroidal
