-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_isogBaseChange_eq_of_isogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:39.282788+00:00
-- url     : https://prove2.me/submissions/87be5d0a-b8c3-40f2-8be7-ab255b95c1fb

import Mathlib
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Definitions.hex_e8.hex_e9.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesLocal
import Definitions.hex_6b.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_BadPrimesFinite
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Theorems.hex_65.hex_a5.Thm_GroundTheory_Global_Elliptic_isogBaseChange_eq_map
import Theorems.hex_c0.hex_e8.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_map_eq_of_forall_conj_eq
import Theorems.hex_ec.hex_26.Thm_GroundTheory_Arith_Abelian_Isogeny_invConst_conj
import Theorems.hex_06.hex_04.Thm_GroundTheory_Arith_Abelian_isogOfHom_toHom
import Theorems.hex_79.hex_bd.Thm_GroundTheory_Global_Elliptic_ELL_map_mul
import Theorems.hex_d6.hex_09.Thm_GroundTheory_Global_Elliptic_endConst_apply
import Theorems.hex_a0.hex_04.Thm_GroundTheory_Global_Elliptic_exists_variableChange_eq_weierstrassCurve
import Theorems.hex_1a.hex_19.Thm_GroundTheory_Global_Elliptic_invConst_comp
import Theorems.hex_89.hex_bd.Thm_GroundTheory_Global_Elliptic_invConst_dualOver_mul
import Theorems.hex_54.hex_bb.Thm_GroundTheory_Global_Elliptic_invConst_ne_zero
import Theorems.hex_09.hex_b1.Thm_GroundTheory_Global_Elliptic_latticeEnd_eq_cmRing_of_ringEquiv
import Theorems.hex_14.hex_3f.Thm_GroundTheory_Global_Elliptic_mem_cmRing
import Theorems.hex_d8.hex_a2.Thm_GroundTheory_Global_Elliptic_range_endConst
import Theorems.hex_c4.hex_00.Thm_GroundTheory_Global_homConst_toHom
import Theorems.hex_3a.hex_9b.Thm_GroundTheory_Global_invConst_isogBaseChange
import Theorems.hex_41.hex_fc.Thm_P2M_GroundTheory_Arith_Abelian_Isogeny_ext__e5b6feb17f3e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain IsLocalRing Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K] {L : IntermediateField K ℂ} [NumberField L]
omit [NumberField L]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {A A' : WeierstrassCurve L} [A.IsElliptic]
    [A'.IsElliptic] (hA : Nonempty (isogEnd (A.baseChange ℂ) ≃+* 𝓞 K)) (φ : Isogeny A A')
    (ψ : Isogeny (A.baseChange ℂ) (A'.baseChange ℂ)) :
    ∃ φ' : Isogeny A A', isogBaseChange φ' = ψ := by
  classical
  suffices h : ∀ g : ℂ ≃ₐ[L] ℂ, ψ.conj g = ψ by
    obtain ⟨φ', hφ'⟩ := ψ.exists_map_eq_of_forall_conj_eq h
    exact ⟨φ', (isogBaseChange_eq_map φ').trans hφ'⟩
  intro g
  set D := dualOver (isogBaseChange (F' := ℂ) φ)
  obtain ⟨Λ, C, hC⟩ := exists_variableChange_eq_weierstrassCurve (A.baseChange ℂ)
  have hΛ : latticeEnd Λ = cmRing (algebraMap K ℂ) := latticeEnd_eq_cmRing_of_ringEquiv
    (algebraMap K ℂ) hK Λ ((latticeEndEquiv Λ).trans ((vcEndEquiv C hC).symm.trans hA.some))
  have hmem : endConst (A.baseChange ℂ) (D.comp ψ).toHom ∈ cmRing (algebraMap K ℂ) := by
    rw [← hΛ, ← range_endConst hC]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := (mem_cmRing (algebraMap K ℂ)).1 hmem
  rw [endConst_apply, homConst_toHom, invConst_comp] at ha
  have hD := invConst_dualOver_mul (isogBaseChange (F' := ℂ) φ)
  rw [invConst_isogBaseChange, degree_isogBaseChange] at hD
  change invConst D * _ = _ at hD
  have hD0 : invConst D ≠ 0 := invConst_ne_zero D
  have hc0 : algebraMap L ℂ (invConst φ) ≠ 0 := by
    rw [← invConst_isogBaseChange]
    exact invConst_ne_zero _
  have hψ : invConst ψ = algebraMap L ℂ (algebraMap K L (algebraMap (𝓞 K) K a) * invConst φ /
      φ.degree) := by
    have hdeg0 : (φ.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.2 φ.degree_pos.ne'
    rw [map_div₀, map_mul, map_natCast, ← IsScalarTower.algebraMap_apply, ha, ← hD]
    field_simp
  have hc : invConst (ψ.conj g) = invConst ψ := by
    rw [Isogeny.invConst_conj, hψ]
    exact g.commutes _
  have hQ : (ψ.conj g).toHom - ψ.toHom = 0 := by
    by_contra hne
    have h0 := invConst_ne_zero (isogOfHom _ hne)
    rw [← homConst_toHom, isogOfHom_toHom, map_sub, homConst_toHom, homConst_toHom, hc,
      sub_self] at h0
    exact h0 rfl
  have hQ' : (ψ.conj g).toHom = ψ.toHom := sub_eq_zero.1 hQ
  have h2 := congrArg Subtype.val hQ'
  exact Isogeny.ext' h2
end GroundTheory.Global.Elliptic
