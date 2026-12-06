-- Prove2me | Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:16:01.289943+00:00
-- url     : https://prove2.me/theorems/06db5087-6407-58ac-be4b-fed1977063ad
-- title:
--   Is Rat Path
-- statement:
--   Definitions and structural lemmas for Is Rat Path, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsRatPath.lean

import Mathlib
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoFromNormalization
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
namespace GlobalTheory.Nef
def evAt {R : Type} [CommRing R] {X : Scheme.{0}} (ξ : Sp R ⟶ X) {U : X.Opens} (h : ⊤ ≤ ξ ⁻¹ᵁ U) : Γ(X, U) →+* R :=
  (Scheme.ΓSpecIso (.of R)).hom.hom.comp (ξ.appLE U ⊤ h).hom
section Path
variable {S : Scheme.{0}} (G : Over S) [GrpObj G] {R : Type} [CommRing R]
def sqr : G.left ⟶ G.left := (𝟙 G * 𝟙 G : G ⟶ G).left
def triv (b : Sp R ⟶ S) : Sp (PowerSeries R) ⟶ G.left := spMap (PowerSeries.C (R := R)) ≫ b ≫ unitSec G
structure IsPath (c : R) (b : Sp R ⟶ S) (ξ : Sp (PowerSeries R) ⟶ G.left) : Prop where

  base : ξ ≫ G.hom = spMap (PowerSeries.C (R := R)) ≫ b

  zero : spMap (PowerSeries.constantCoeff (R := R)) ≫ ξ = b ≫ unitSec G

  scale : spMap (PowerSeries.rescale c) ≫ ξ = ξ ≫ sqr G
def HasTan {n : ℕ} (b : Sp R ⟶ S) (ξ : Sp (PowerSeries R) ⟶ G.left) {V : S.Opens} (τ : Fin n → Γ(Lie G, V))
    (w : Fin n → R) : Prop :=
  ∀ (U : G.left.Opens) (hU : ⊤ ≤ ξ ⁻¹ᵁ U) (V' : S.Opens) (hV : V' ≤ V) (he : V' ≤ unitSec G ⁻¹ᵁ U)
    (hb : ⊤ ≤ b ⁻¹ᵁ V') (f : Γ(G.left, U)),
    PowerSeries.coeff 1 (evAt ξ hU f) = ∑ i, w i * evAt b hb (dualApp (τ i) hV (dUnit G he f))
structure StalkData (s : S) (π : S.presheaf.stalk s →+* G.left.presheaf.stalk (unitSec G s))
    (ε : G.left.presheaf.stalk (unitSec G s) →+* S.presheaf.stalk s)
    (m : G.left.presheaf.stalk (unitSec G s) →+* G.left.presheaf.stalk (unitSec G s)) : Prop where

  str : Spec.map (CommRingCat.ofHom π) ≫ S.fromSpecStalk s = G.left.fromSpecStalk _ ≫ G.hom

  unit : Spec.map (CommRingCat.ofHom ε) ≫ G.left.fromSpecStalk _ = S.fromSpecStalk s ≫ unitSec G

  sq : Spec.map (CommRingCat.ofHom m) ≫ G.left.fromSpecStalk _ = G.left.fromSpecStalk _ ≫ sqr G
end Path
def IsRatPath {F : Type} [Field F] {Y : Scheme.{0}} (ξ : Sp (PowerSeries F) ⟶ Y) : Prop :=
  ∃ β : Sp (RatFunc F) ⟶ Y, spMap (algebraMap (RatFunc F) (LaurentSeries F)) ≫ β =
    spMap (algebraMap (PowerSeries F) (LaurentSeries F)) ≫ ξ
def RatRigid {S : Scheme.{0}} (G : Over S) [GrpObj G] {F : Type} [Field F] (b : Sp F ⟶ S) : Prop :=
  ∀ ξ : Sp (PowerSeries F) ⟶ G.left, IsPath G 2 b ξ → IsRatPath ξ → ξ = triv G b
def LocFrame {k K : Type} [Field k] [Field K] [Algebra k K] {C : Scheme.{0}} (x : Sp K ⟶ C) {W : C.Modules} {r : ℕ}
    {V₀ : C.Opens} (s : Fin r → Γ(W, V₀)) (v : Place k K) (g : Matrix (Fin r) (Fin r) K) : Prop :=
  ∃ (b : Sp v.O ⟶ C) (V : C.Opens) (t : Fin r → Γ(W, V)) (V' : C.Opens) (h₀ : V' ≤ V₀) (h₁ : V' ≤ V)
    (hx : ⊤ ≤ x ⁻¹ᵁ V') (M : Matrix (Fin r) (Fin r) Γ(C, V')),
    spMap v.O.subtype ≫ b = x ∧ ⊤ ≤ b ⁻¹ᵁ V ∧ IsFrame t ∧
      (∀ j, resM W h₀ (s j) = ∑ i, M i j • resM W h₁ (t i)) ∧ g = M.map (evAt x hx)
def IsGenOver (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)]
    (x : Sp K ⟶ C) : Prop :=
  NeronCurve.IsCurve k C ∧ NeronCurve.IsGen x ∧ x ≫ strHom k C = spMap (algebraMap k K)
end GlobalTheory.Nef


