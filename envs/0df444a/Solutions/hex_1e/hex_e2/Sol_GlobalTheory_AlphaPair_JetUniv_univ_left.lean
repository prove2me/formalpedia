-- Prove2me | solution 1 for GlobalTheory.AlphaPair.JetUniv.univ_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:01:13.134733+00:00
-- url     : https://prove2.me/submissions/3daf265d-4678-44ec-9392-ca2e512409ba

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_ae.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalChartPointsOverFieldPoint
import Theorems.hex_ea.hex_b0.Thm_GlobalTheory_AlphaPair_JetUniv_eq_one_iff
import Theorems.hex_f2.hex_3f.Thm_GlobalTheory_AlphaPair_JetUniv_univ_over
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bf.hex_c4.Thm_GlobalTheory_ChartBaseChange_exists_pt_of_aug
import Theorems.hex_dd.hex_14.Thm_GlobalTheory_ChartBaseChange_fib_cond
import Theorems.hex_2f.hex_01.Thm_GlobalTheory_ChartBaseChange_fib_ker
import Theorems.hex_0f.hex_f0.Thm_GlobalTheory_ChartBaseChange_pt_eps_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.JetUniv
open GlobalTheory.ChartBaseChange (fib fibLift fibFst fibSnd fib_cond fib_ker exists_pt_of_aug pt_eps_self)
variable {V : Type} [CommRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
namespace GlobalTheory.AlphaPair.JetUniv
theorem _root_.solution [IsLocalRing V] {x : GlobalTheory.PowGerm.JetPts G κ} (hx : GlobalTheory.PowGerm.IsUnivJ G κ x)
    {A Ω : Type} [CommRing A] [Algebra V A] [CommRing Ω] [Algebra V Ω] (q : A →ₐ[V] Ω) (hq : Function.Surjective q)
    {m : ℕ} (hJ : RingHom.ker q ^ (m + 1) = ⊥) (y : Sp A ⟶ G.left) (hw : y ≫ G.hom = spMap (algebraMap V A))
    (hy : spMap (q : A →+* Ω) ≫ y = spMap (algebraMap V Ω) ≫ unitSec G) :
    ∃! ψ : Jet V κ m →ₐ[V] A, (∀ i, q (ψ (Ideal.Quotient.mk _ (MvPolynomial.X i))) = 0) ∧
      y = spMap (ψ : Jet V κ m →+* A) ≫ lft (x m) :=
  univ_over hx q hq hJ (Over.homMk y hw) ((eq_one_iff _).2 hy)
end GlobalTheory.AlphaPair.JetUniv
