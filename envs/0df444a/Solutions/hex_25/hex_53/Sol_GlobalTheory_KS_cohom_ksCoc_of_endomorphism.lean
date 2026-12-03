-- Prove2me | solution 1 for GlobalTheory.KS.cohom_ksCoc_of_endomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:29:17.102801+00:00
-- url     : https://prove2.me/submissions/a87d98b4-6793-48e2-9000-70b699ecaab4

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangentStatement
import Definitions.hex_aa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHomStatement
import Definitions.hex_9e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsBasisVerticalDerivationsStatement
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_79.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KodairaSpencerClassCohomologousAlongEndomorphism
import Theorems.hex_e9.hex_50.Thm_GlobalTheory_KS_EndClass_cohom_of_basis
import Theorems.hex_8b.hex_2b.Thm_GlobalTheory_T_exists_unique_invariantVectorField_of_tangent
import Theorems.hex_78.hex_e8.Thm_GlobalTheory_T_invariantVectorFields_along_groupHom
import Theorems.hex_66.hex_a8.Thm_GlobalTheory_T_invariantVectorFields_basis_verticalDerivations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
open GlobalTheory.KS.EndClass
namespace GlobalTheory.KS
theorem _root_.solution : ∀ (K : Type) [Field K] (A₀ : Over (Sp K)) [GrpObj A₀] (g : ℕ) (v : Fin g → (epsR K ⟶ A₀)) (dd : Fin g → ∀ O : A₀.left.Opens, Γ(A₀.left, O) → Γ(A₀.left, O)), Smooth A₀.hom → IsLieBasis v → (∀ a, IsInvDer (v a) (dd a)) → ∀ (R : Type) [CommRing R] (x₀ : R →+* K) (X : Scheme.{0}) (p : X ⟶ Sp R) (m : A₀.left ⟶ X), IsPullback m A₀.hom p (spMap x₀) → ∀ (I : Type) (W : I → X.Opens) (D : R → K) d θ (f : X ⟶ X) (f₀ : A₀ ⟶ A₀) (F : Matrix (Fin g) (Fin g) K), KSCoc A₀.hom p m D W dd d θ → IsMonHom f₀ → f ≫ p = p → f₀.left ≫ m = m ≫ f → (∀ j, IsLieComb (fun i => F i j) v (v j ≫ f₀)) → ∀ x, Cohom f₀.left _ (lc A₀.hom (F x) θ) (θ x) := by
  intro K _ A₀ _ g v dd hs hv hdd R _ x₀ X p m hpb I W D d θ f f₀ F hc hf₀ hp hm hF x
  have hT : ∀ a, IsTangent (v a) := by
    unfold IsLieBasis at hv
    exact hv.1
  have hb : IsBasis A₀.hom p m dd := GlobalTheory.T.invariantVectorFields_basis_verticalDerivations K A₀ g v dd hs hv hdd R x₀ X p m hpb
  have hres : ∀ a O O' (s : Γ(A₀.left, O)), O' ≤ O → dd a O' (rsT s O') = rsT (dd a O s) O' :=
    fun a O O' s h => ((GlobalTheory.T.exists_unique_invariantVectorField_of_tangent K A₀ (v a) (hT a)).2 (dd a) (hdd a)).2.2.1 O O' s h
  have hend : ∀ j (O : A₀.left.Opens) (s : Γ(A₀.left, O)), dd j (f₀.left ⁻¹ᵁ O) ((f₀.left.app O).hom s) =
      ∑ a, constFn A₀.hom _ (F a j) * (f₀.left.app O).hom (dd a O s) :=
    fun j O s => GlobalTheory.T.invariantVectorFields_along_groupHom K A₀ A₀ f₀ g v dd (v j) (dd j) (fun i => F i j) hf₀ hT (hT j) hdd (hdd j) (hF j) O s
  exact cohom_of_basis hb hc f f₀.left hp (Over.w f₀) hm F hres hend x
end GlobalTheory.KS
