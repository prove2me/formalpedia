-- Prove2me | Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianCubeFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianCubeFunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:03.218495+00:00
-- url     : https://prove2.me/theorems/3020f575-fb3b-58a9-969c-696953a6c912
-- title:
--   Polarized Abelian Cube Function
-- statement:
--   Definitions and structural lemmas for Polarized Abelian Cube Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedAbelianCubeFunction.lean

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.WeilIntegral
section Gens
variable {S : Scheme.{0}} {X : Scheme.{0}} (M : LB X) (T : Over S)
def HasGen (F : ∀ (U : Type) [CommGroup U], ((T.left ⟶ X) → U) → U)
    (f : ∀ (T' : Over S) (_ : T' ⟶ T) (p : T'.left) (_ : (T'.left ⟶ X) → M.ι), (T'.left.presheaf.stalk p)ˣ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (φ : K → (T.left ⟶ X)) (ε : K → ℤ) (t : LB.Gen (LB.LinComb M φ ε)), t.IsGen ∧
    (∀ (U : Type) [CommGroup U] (h : (T.left ⟶ X) → U), ∏ k, h (φ k) ^ ε k = F U h) ∧
    ∀ (T' : Over S) (σ : T' ⟶ T) (p : T'.left) (J : (T'.left ⟶ X) → M.ι), Good M p J → val t σ.left p J = f T' σ p J
variable {M T}
theorem range_subset_of_preimage {Z : Scheme.{0}} {V : X.Opens} {ψ : Z ⟶ X} (h : ψ ⁻¹ᵁ V = ⊤) :
    Set.range ψ ⊆ Set.range V.ι := by
  rintro _ ⟨z, rfl⟩
  have : z ∈ ψ ⁻¹ᵁ V := h ▸ trivial
  exact ⟨⟨ψ z, this⟩, rfl⟩
open Classical in

def genVal {V : X.Opens} (g : LB.Gen (M.pull V.ι)) {Z : Scheme.{0}} (p : Z) (J : (Z ⟶ X) → M.ι) (ψ : Z ⟶ X) :
    (Z.presheaf.stalk p)ˣ :=
  if h : ψ ⁻¹ᵁ V = ⊤ then val g (IsOpenImmersion.lift V.ι ψ (range_subset_of_preimage h)) p J else 1
end Gens
section Cube
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
def diff₂ {G U : Type} [Mul G] [CommGroup U] (h : G → U) (z b d : G) : U :=
  h (z * b * d) * (h (z * b))⁻¹ * (h (z * d))⁻¹ * h z
def cubeVal {G U : Type} [Mul G] [CommGroup U] (θ : G → G → G → U) (h : G → U) (z a b d : G) : U :=
  θ (z * a) b d * (θ z b d)⁻¹ * (diff₂ h (z * a) b d)⁻¹ * diff₂ h z b d
variable {V : A.left.Opens} (g : LB.Gen (L.L.pull V.ι)) (hg : g.IsGen)
end Cube
section Main
def unitOf {R : Type} [CommRing R] : Γ(Sp R, ⊤)ˣ →* Rˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.toMonoidHom
end Main
end GlobalTheory.WeilIntegral


