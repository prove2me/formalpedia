-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.ros_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:07:57.850209+00:00
-- url     : https://prove2.me/submissions/bcd130c6-3f9b-42e2-9dc9-8039bddb439b

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_44.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (f g : A ⟶ A) [IsMonHom f] [IsMonHom g]
    (u : LB.Gen (LB.LinComb L.L (rosatiφ A f g) rosatiε)) (hu : u.IsGen)
    (n : LB.Gen.Corr L.L _ _ _ _ (LB.pullGen L.L _ _ u (zero2 A)) (LB.oneGen L.L)) {T : Over S} {z : T.left} {J}
    (hJ : Good L.L z J) {k : ℕ} {x y : T ⟶ A} (hx : x ^ k = 1) (hy : y ^ k = 1) :
    cubN (cubV c z J) k 1 y (x ≫ f) * (cubN (cubV c z J) k 1 (x ≫ f) y)⁻¹ =
      cubN (cubV c z J) k 1 (y ≫ g) x * (cubN (cubV c z J) k 1 x (y ≫ g))⁻¹ := by
  have C : IsCub (cubV c z J) := isCub_cubV c hJ
  have ra := fun x x' y => ros_add c hG hA f g u hu n hJ x x' y
  have u₁ : val₂ u z J (1 : T ⟶ A) y = 1 := by
    have e := (ra 1 1 y).1
    rw [_root_.mul_one, MonObj.one_comp f, C.face, C.face, _root_.mul_one, _root_.one_mul] at e
    exact mul_eq_left.1 e.symm
  have u₂ : val₂ u z J x (1 : T ⟶ A) = 1 := by
    have e := (ra 1 1 x).2
    rw [_root_.mul_one, MonObj.one_comp g, C.face₃, C.face₃, _root_.mul_one, _root_.one_mul] at e
    exact mul_eq_left.1 e.symm
  have E := fun {p q : (T.left.presheaf.stalk z)ˣ} (e : p = q) => congrArg Additive.ofMul e
  have a : ∀ j, val₂ u z J (x ^ j) y * cubN (cubV c z J) j 1 x (y ≫ g) =
      cubN (cubV c z J) j 1 (x ≫ f) y * val₂ u z J x y ^ j := fun j => by
    induction j with
    | zero => simp [cubN, u₁]
    | succ j ih =>
      have e := (ra (x ^ j) x y).1
      rw [MonObj.pow_comp] at e
      simp only [cubN, Finset.prod_range_succ, _root_.one_mul, pow_succ] at ih ⊢
      apply Additive.ofMul.injective
      have b₁ := E ih; have b₂ := E e
      simp only [ofMul_mul] at b₁ b₂ ⊢
      linear_combination (norm := abel) b₁ + b₂
  have b : ∀ j, val₂ u z J x (y ^ j) * cubN (cubV c z J) j 1 (y ≫ g) x =
      cubN (cubV c z J) j 1 y (x ≫ f) * val₂ u z J x y ^ j := fun j => by
    induction j with
    | zero => simp [cubN, u₂]
    | succ j ih =>
      have e := (ra (y ^ j) y x).2
      rw [MonObj.pow_comp, C.s01 x, C.s12 _ x, C.s01 (x ≫ f), C.s12 _ (x ≫ f)] at e
      simp only [cubN, Finset.prod_range_succ, _root_.one_mul, pow_succ] at ih ⊢
      apply Additive.ofMul.injective
      have b₁ := E ih; have b₂ := E e
      simp only [ofMul_mul] at b₁ b₂ ⊢
      linear_combination (norm := abel) b₁ + b₂
  have a' := a k
  have b' := b k
  rw [hx, u₁, _root_.one_mul] at a'
  rw [hy, u₂, _root_.one_mul] at b'
  rw [a', b', mul_inv, _root_.mul_mul_mul_comm, mul_inv_cancel, _root_.mul_one]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
