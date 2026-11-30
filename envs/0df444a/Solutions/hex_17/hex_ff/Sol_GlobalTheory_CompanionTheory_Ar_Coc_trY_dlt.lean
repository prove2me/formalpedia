-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.trY_dlt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:49:15.977234+00:00
-- url     : https://prove2.me/submissions/fc5f535b-8aff-4b9c-9706-759b176c1f1f

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Theorems.hex_45.hex_9a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Coc_spMap_to__63be8b293e1d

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
theorem _root_.solution (p : ℕ) (hp : 1 ≤ p) : ((trY G x p hp).appTop).hom (dlt G x p) = dlt G x 1 := by
  have e : trY G x p hp ≫ (fst (Tm x p) G).left = (fst (Tm x 1) G).left ≫ (homAt x (toFirst k p hp)).left := by
    rw [trY, ← Over.comp_left, whiskerRight_fst, Over.comp_left]
  have e' := congrArg (fun q => (q.appTop).hom (toΓ (Jet k Unit p) (Ideal.Quotient.mk _ (MvPolynomial.X ())))) e
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at e'
  rw [dlt, e', dlt]
  congr 1
  exact spMap_toΓ _ _
end GlobalTheory.CompanionTheory.Ar.Coc
