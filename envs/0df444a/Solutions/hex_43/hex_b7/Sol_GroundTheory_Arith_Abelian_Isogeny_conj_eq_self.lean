-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.conj_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:23:55.073867+00:00
-- url     : https://prove2.me/submissions/8392724a-4f1f-4a2a-a884-e56e5e31494f

import Mathlib
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Theorems.hex_ae.hex_25.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_conj
import Theorems.hex_b1.hex_3c.Thm_GroundTheory_Global_galPointsHom_eq_self_of_zsmul_eq_zero
import Theorems.hex_0d.hex_3f.Thm_GroundTheory_Arith_Abelian_Isogeny_card_ker_le_degree
import Theorems.hex_75.hex_0f.Thm_GroundTheory_Arith_Abelian_card_zsmul_eq_zero
import Theorems.hex_de.hex_06.Thm_GroundTheory_Arith_Abelian_isogOfHom_val
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_41.hex_fc.Thm_P2M_GroundTheory_Arith_Abelian_Isogeny_ext__e5b6feb17f3e
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [DecidableEq Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution [IsAlgClosed Ω] (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ z : Ω, IsAlgebraic F z → g z = z)
    (ψ : Isogeny (E.baseChange Ω) (E'.baseChange Ω)) : ψ.conj g = ψ := by
  have hfix : ∀ {n : ℤ}, n ≠ 0 → ∀ R : (E.baseChange Ω).toAffine.Point, n • R = 0 →
      (ψ.conj g).pointMap R = ψ.pointMap R := by
    intro n hn R hR
    have h1 := ψ.pointMap_conj g R
    rw [galPointsHom_eq_self_of_zsmul_eq_zero g hg hn hR] at h1
    rw [h1]
    apply galPointsHom_eq_self_of_zsmul_eq_zero g hg hn
    rw [← Isogeny.pointHom_apply, ← map_zsmul, hR, map_zero]
  set χ := (ψ.conj g).1 - ψ.1 with hχ
  have hmem : χ ∈ isogHom (E.baseChange Ω) (E'.baseChange Ω) :=
    (isogHom _ _).sub_mem (ψ.conj g).respectsAdd ψ.respectsAdd
  by_contra hne
  have hχ0 : (⟨χ, hmem⟩ : isogHom (E.baseChange Ω) (E'.baseChange Ω)) ≠ 0 := by
    intro h0
    apply hne
    apply Isogeny.ext'
    have h0' := congrArg Subtype.val h0
    exact sub_eq_zero.mp h0'
  set φχ := isogOfHom ⟨χ, hmem⟩ hχ0
  have hker : ∀ {n : ℤ}, n ≠ 0 → ∀ R, n • R = 0 → R ∈ φχ.pointHom.ker := by
    intro n hn R hR
    rw [AddMonoidHom.mem_ker, Isogeny.pointHom_apply]
    apply Isogeny.pointMap_eq_of_map_translate
    rw [isogOfHom_val, map_zero, add_zero]
    show Point.map _ ((ψ.conj g).1 - ψ.1) = (ψ.conj g).1 - ψ.1
    rw [map_sub, Isogeny.map_translate, Isogeny.map_translate, hfix hn R hR]
    abel
  obtain ⟨ℓ, hℓ2, hℓ⟩ : ∃ ℓ : ℕ, 2 ≤ ℓ ∧ (ℓ : Ω) ≠ 0 := by
    by_cases h2 : ((2 : ℕ) : Ω) = 0
    · refine ⟨3, by norm_num, ?_⟩
      have e : ((3 : ℕ) : Ω) = ((2 : ℕ) : Ω) + 1 := by push_cast; ring
      rw [e, h2, zero_add]
      exact one_ne_zero
    · exact ⟨2, le_refl 2, h2⟩
  set d := φχ.degree
  set n : ℤ := (ℓ : ℤ) ^ (d + 1) with hn
  have hnΩ : (n : Ω) ≠ 0 := by
    rw [hn]
    push_cast
    exact pow_ne_zero _ hℓ
  have hn0 : n ≠ 0 := fun h => hnΩ (by rw [h, Int.cast_zero])
  have hcard := card_zsmul_eq_zero (E.baseChange Ω) hnΩ
  have hle : Nat.card {P : (E.baseChange Ω).toAffine.Point // n • P = 0} ≤
      Nat.card φχ.pointHom.ker :=
    Nat.card_le_card_of_injective (fun P => ⟨P.1, hker hn0 P.1 P.2⟩)
      (by intro a b h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
  have hkd := φχ.card_ker_le_degree
  have hnat : n.natAbs = ℓ ^ (d + 1) := by
    rw [hn, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hcard, hnat] at hle
  have h2 : d < 2 ^ (d + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h3 : 2 ^ (d + 1) ≤ ℓ ^ (d + 1) := Nat.pow_le_pow_left hℓ2 _
  have h4 : ℓ ^ (d + 1) ≤ (ℓ ^ (d + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
