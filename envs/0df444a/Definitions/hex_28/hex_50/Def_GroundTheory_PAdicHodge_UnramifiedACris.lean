-- Prove2me | Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
-- name    : GroundTheory_PAdicHodge_UnramifiedACris
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:19:40.813488+00:00
-- url     : https://prove2.me/theorems/2850050c-992f-5082-8f72-b0257d627cc1
-- title:
--   Unramified ACris
-- statement:
--   Definitions and structural lemmas for Unramified ACris, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedACris.lean

import Mathlib
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_42.hex_18.Def_GroundTheory_LocalFields_Unramified
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_0a.hex_11.Thm_GroundTheory_LocalField_map_maximalIdeal_eq_iff
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_2c.hex_7f.Thm_GroundTheory_PAdicHodge_integer_eq_normInteger
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open ValuativeRel IsLocalRing
namespace UnramifiedACris
variable {p : ℕ} [hp : Fact p.Prime]
variable (p) in

theorem irreducible_p : Irreducible (p : 𝒪[ℚ_[p]]) := by
  have h := (MulEquiv.irreducible_iff
    (f := (GroundTheory.LocalField.PadicRank.padicIntEquivInteger p).toMulEquiv)
    (x := (p : ℤ_[p]))).2 PadicInt.irreducible_p
  simpa using h
variable (K₀ : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K₀]
omit [FiniteDimensional ℚ_[p] K₀] in

theorem mem_integer_iff (x : K₀) : x ∈ 𝒪[K₀] ↔ ‖(x : PadicAlgCl p)‖ ≤ 1 := by
  rw [integer_eq_normInteger, mem_normInteger]
  rfl
theorem natCast_p_mem_maximalIdeal : (p : 𝒪[K₀]) ∈ 𝓂[K₀] := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 : ((((p : 𝒪[K₀]) * v : 𝒪[K₀]) : K₀) : PadicAlgCl p) = 1 := by rw [hv]; rfl
  have hv1 : ‖(((v : 𝒪[K₀]) : K₀) : PadicAlgCl p)‖ ≤ 1 := (mem_integer_iff K₀ _).1 v.2
  have h2 : ‖((((p : 𝒪[K₀]) * v : 𝒪[K₀]) : K₀) : PadicAlgCl p)‖ < 1 := by
    have : ((((p : 𝒪[K₀]) * v : 𝒪[K₀]) : K₀) : PadicAlgCl p) =
        (p : PadicAlgCl p) * (((v : 𝒪[K₀]) : K₀) : PadicAlgCl p) := by
      simp
    rw [this, norm_mul]
    calc ‖(p : PadicAlgCl p)‖ * ‖(((v : 𝒪[K₀]) : K₀) : PadicAlgCl p)‖
        ≤ ‖(p : PadicAlgCl p)‖ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]
        exact Padic.norm_p_lt_one
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2
instance charP_residueField : CharP 𝓀[K₀] p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (residue 𝒪[K₀]), residue_eq_zero_iff]
    exact natCast_p_mem_maximalIdeal K₀)
theorem exists_eq_p_mul_of_mem_maximalIdeal
    [GroundTheory.LocalField.IsUnramified ℚ_[p] K₀] {x : 𝒪[K₀]} (hx : x ∈ 𝓂[K₀]) :
    ∃ y : 𝒪[K₀], x = p * y := by
  rw [← (GroundTheory.LocalField.map_maximalIdeal_eq_iff ℚ_[p] K₀).2 inferInstance,
    (irreducible_p p).maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.mem_span_singleton] at hx
  exact hx
def integerToCp : 𝒪[K₀] →+* normInteger ℂ_[p] :=
  RingHom.codRestrict ((algebraMap (PadicAlgCl p) ℂ_[p]).comp
    ((algebraMap K₀ (PadicAlgCl p)).comp (𝒪[K₀]).subtype)) (normInteger ℂ_[p]) fun x => by
    rw [mem_normInteger, RingHom.comp_apply, ← PadicComplex.coe_eq, PadicComplex.norm_extends]
    exact (mem_integer_iff K₀ x).1 x.2
variable [GroundTheory.LocalField.IsUnramified ℚ_[p] K₀]
def residueToModP : 𝓀[K₀] →+* ModP (normInteger ℂ_[p]) p :=
  Ideal.Quotient.lift (𝓂[K₀]) ((Ideal.Quotient.mk _).comp (integerToCp K₀)) fun x hx => by
    obtain ⟨y, rfl⟩ := exists_eq_p_mul_of_mem_maximalIdeal K₀ hx
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
def residueToPreTilt : 𝓀[K₀] →+* PreTilt (normInteger ℂ_[p]) p :=
  Perfection.lift p 𝓀[K₀] (ModP (normInteger ℂ_[p]) p) (residueToModP K₀)
def wittToAInf : WittVector p 𝓀[K₀] →+* AInf ℂ_[p] p :=
  WittVector.map (residueToPreTilt K₀)
def wittToACris : WittVector p 𝓀[K₀] →+* ACris.ACris ℂ_[p] p :=
  (algebraMap (AInf ℂ_[p] p) (ACris.ACris ℂ_[p] p)).comp (wittToAInf K₀)
end UnramifiedACris
end GroundTheory.PAdicHodge


