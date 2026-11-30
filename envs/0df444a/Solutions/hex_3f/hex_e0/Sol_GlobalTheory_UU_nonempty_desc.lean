-- Prove2me | solution 1 for GlobalTheory.UU.nonempty_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:42.702239+00:00
-- url     : https://prove2.me/submissions/50f07e6e-7b43-48e7-8ac6-1a5e825ef0e1

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_5a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitRatio
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsStalkHom
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDescendThrough
import Theorems.hex_65.hex_1f.Thm_GlobalTheory_UU_PackageDescent_exists_action
import Theorems.hex_9f.hex_08.Thm_GlobalTheory_UU_PackageDescent_exists_biTriv_inv
import Theorems.hex_36.hex_bb.Thm_GlobalTheory_UU_PackageDescent_exists_descent
import Theorems.hex_5b.hex_9f.Thm_GlobalTheory_CubTrivTorus_cubTriv_delta_and_even_unique
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_EquivDesc_main
import Theorems.hex_2e.hex_7e.Thm_GlobalTheory_UU_biTriv_unique
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU
open PackageDescent
namespace GlobalTheory.UU
theorem _root_.solution : ∀ (S : Scheme.{0}) [ConnectedSpace S] (X : Type) [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (G : Over S) [GrpObj G] [IsCommMonObj G] [ConnectedSpace G.left] (Q : TQ G X) (P : CP G),
    Nonempty (BiTriv P.c Q.i) → (∃ σ : CubTriv P.c Q.i, σ.Even) → Nonempty (Q.Desc P) := by
  intro S _ X _ _ _ G _ _ _ Q P ⟨s⟩ ⟨σ, hσ⟩
  have := Q.q_hom
  have := Q.i_hom
  have := Q.q_flat
  have := Q.q_surj
  have := Q.q_affine
  obtain ⟨a, ha, va⟩ := exists_action s σ
  obtain ⟨M, w, hM, hw, hv⟩ := GlobalTheory.EquivDesc.main S X G Q P.L.L P.L.isLB a ha fun T t t' x z J hJ => by
    rw [va _ _ _ z J hJ, va _ _ _ z J hJ, va _ _ _ z J hJ, (GlobalTheory.CubTrivTorus.cubTriv_delta_and_even_unique S X G P Q.i Q.i_hom).1 s σ T t t' z J hJ,
      s.law1 _ _ _ _ z J hJ, s.law2 _ _ _ _ z J hJ]
    ac_rfl
  have ker : ∀ {T : Over S} (x x' : T ⟶ G), x ≫ Q.q = x' ≫ Q.q → ∃ t : T ⟶ splitTorus S X, x = (t ≫ Q.i) * x' := by
    intro T x x' e
    have h : (x * x'⁻¹) ≫ Q.q = toUnit T ≫ η[Q.B] := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, e, mul_inv_cancel]
      rfl
    exact ⟨Q.isKernel.lift _ _ h, by rw [Q.isKernel.lift_fst, inv_mul_cancel_right]⟩
  have tr : ∀ (T : Over S) (z : T.left) (I J), Good M z I → Good P.L.L z J → ∀ (t : T ⟶ splitTorus S X) (x : T ⟶ G),
      isoV Q.q w z I J ((t ≫ Q.i) * x) * (val s.s (lift t x).left z J * val σ.s t.left z J) = isoV Q.q w z I J x := by
    intro T z I J hI hJ t x
    have e : ((t ≫ Q.i) * x).left ≫ Q.q.left = x.left ≫ Q.q.left := by
      rw [← Over.comp_left, ← Over.comp_left, MonObj.mul_comp, Category.assoc, Q.isKernel.w, ← Category.assoc,
        toUnit_unique (t ≫ toUnit _) (toUnit T), ← Hom.one_def, _root_.one_mul]
    rw [isoV, isoV, e, ← va T t x z J hJ]
    exact hv T t x z J _ hJ (hI (x.left ≫ Q.q.left))
  obtain ⟨s', vs'⟩ := exists_biTriv_inv s
  obtain rfl : s = s' := biTriv_unique S X G P.L P.c Q.i Q.i_hom s s'
  obtain ⟨N, w', h⟩ := exists_descent Q.q P hM w hw (fun T z I J hI hJ x x' y u e => by
      obtain ⟨t, rfl⟩ := ker x x' e
      have a₁ := tr T z I J hI hJ t (x' * y * u)
      have a₂ := tr T z I J hI hJ t (x' * y)
      have a₃ := tr T z I J hI hJ t (x' * u)
      have a₄ := tr T z I J hI hJ t x'
      have b₁ := s.law2 T t (x' * y) u z J hJ
      have b₂ := s.law2 T t x' u z J hJ
      have C := isCub_cubV P.c hJ
      have b₃ := C.coc (t ≫ Q.i) x' y u
      simp only [diff₃, _root_.mul_assoc (t ≫ Q.i)]
      apply Additive.ofMul.injective
      have E := fun {p q : (T.left.presheaf.stalk z)ˣ} (e : p = q) => congrArg Additive.ofMul e
      replace a₁ := E a₁; replace a₂ := E a₂; replace a₃ := E a₃; replace a₄ := E a₄
      replace b₁ := E b₁; replace b₂ := E b₂; replace b₃ := E b₃
      simp only [ofMul_mul, ofMul_inv] at a₁ a₂ a₃ a₄ b₁ b₂ b₃ ⊢
      linear_combination (norm := abel) a₁ - a₂ - a₃ + a₄ - b₁ + b₂ + b₃)
    (fun T z I J hI hJ x x' e => by
      obtain ⟨t, rfl⟩ := ker x x' e
      have a₁ := tr T z I J hI hJ t⁻¹ x'⁻¹
      have a₂ := tr T z I J hI hJ t x'
      have b₁ := vs' T t x' z J hJ
      have b₂ := hσ T t z J hJ
      rw [GrpObj.inv_comp, ← mul_inv] at a₁
      apply Additive.ofMul.injective
      have E := fun {p q : (T.left.presheaf.stalk z)ˣ} (e : p = q) => congrArg Additive.ofMul e
      replace a₁ := E a₁; replace a₂ := E a₂; replace b₁ := E b₁; replace b₂ := E b₂
      simp only [ofMul_mul, ofMul_inv] at a₁ a₂ b₁ b₂ ⊢
      linear_combination (norm := abel) a₁ - a₂ + b₁ - b₂)
    (by simp)
  exact ⟨⟨N, w', h⟩⟩
end GlobalTheory.UU
