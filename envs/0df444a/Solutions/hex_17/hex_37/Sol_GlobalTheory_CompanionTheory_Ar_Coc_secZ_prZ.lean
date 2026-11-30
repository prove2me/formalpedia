-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.secZ_prZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:49:14.793345+00:00
-- url     : https://prove2.me/submissions/a3882cda-b475-40ca-a467-af274572c785

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Theorems.hex_a1.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Coc_secZ_snd
import Theorems.hex_18.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Coc_secZ_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
namespace GlobalTheory.CompanionTheory.Ar.Coc
theorem _root_.solution (m : ℕ) : secZ G x m ≫ prZ G x m = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, prZ_fst, Category.id_comp]; exact secZ_snd G x m
  · rw [Category.assoc, prZ_snd, Category.id_comp, ← Category.assoc, secZ_fst, Category.assoc]
    have := spMap_comp_alg (S := k) (A := Jet k Unit m) (B := k) jetAug
    erw [this]
    simp [spMap]
end GlobalTheory.CompanionTheory.Ar.Coc
