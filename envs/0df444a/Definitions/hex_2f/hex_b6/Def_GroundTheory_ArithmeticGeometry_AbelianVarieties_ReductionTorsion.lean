-- Prove2me | Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:03:01.795174+00:00
-- url     : https://prove2.me/theorems/2fb6294f-caa2-5938-bcaa-ae2cb8b02ee1
-- title:
--   Reduction Torsion
-- statement:
--   Definitions and structural lemmas for Reduction Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/ReductionTorsion.lean

import Mathlib
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
import Theorems.hex_a5.hex_be.Thm_GroundTheory_Arith_Abelian_E1_le_E0
import Theorems.hex_1c.hex_e9.Thm_GroundTheory_Arith_Abelian_E1_nsmul_bijective
import Theorems.hex_d4.hex_0b.Thm_GroundTheory_Arith_Abelian_eq_zero_of_mem_E1_of_nsmul_eq_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom


set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
section Congr
variable {F : Type*} [Field F] [DecidableEq F]
def pointCongr {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst h
  exact AddEquiv.refl _
end Congr
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
theorem isUnit_natCast_iff_residue_ne_zero (n : ℕ) : IsUnit (n : 𝒪) ↔ (n : ResidueField 𝒪) ≠ 0 := by
  rw [← map_natCast (residue 𝒪) n, ne_eq, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    not_not]
variable [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
theorem eq_zero_of_reduceHom_eq_zero {n : ℕ} (hn : (n : ResidueField 𝒪) ≠ 0) (P : E0 K W)
    (hnP : n • P = 0) (hP : reduceHom K W P = 0) : P = 0 := by
  have h1 := (reduceHom_eq_zero_iff K W P).mp hP
  have h2 : n • (P : (curveK K W).Point) = 0 := by
    rw [← AddSubgroup.coe_nsmul, hnP, AddSubgroup.coe_zero]
  exact Subtype.ext (eq_zero_of_mem_E1_of_nsmul_eq_zero K W
    ((isUnit_natCast_iff_residue_ne_zero n).mpr hn) h1 h2)
theorem reduceHom_injOn_torsion {n : ℕ} (hn : (n : ResidueField 𝒪) ≠ 0) {P Q : E0 K W}
    (hP : n • P = 0) (hQ : n • Q = 0) (h : reduceHom K W P = reduceHom K W Q) : P = Q := by
  have := eq_zero_of_reduceHom_eq_zero K W hn (P - Q) (by rw [nsmul_sub, hP, hQ, sub_zero])
    (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this
def reduceTorsionHom (n : ℕ) :
    AddSubgroup.torsionBy (E0 K W) n →+ AddSubgroup.torsionBy (curveRed W).Point n :=
  ((reduceHom K W).comp (AddSubgroup.torsionBy (E0 K W) n).subtype).codRestrict _ fun P => by
    rw [AddSubgroup.torsionBy.nsmul_iff, AddMonoidHom.comp_apply, ← map_nsmul,
      AddSubgroup.subtype_apply, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]
theorem coe_reduceTorsionHom_apply (n : ℕ) (P : AddSubgroup.torsionBy (E0 K W) n) :
    (reduceTorsionHom K W n P : (curveRed W).Point) = reduceHom K W P :=
  rfl
theorem reduceTorsionHom_bijective {n : ℕ} (hn : (n : ResidueField 𝒪) ≠ 0) :
    Function.Bijective (reduceTorsionHom K W n) := by
  have hu := (isUnit_natCast_iff_residue_ne_zero n).mpr hn
  refine ⟨fun P Q h => ?_, fun R => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [coe_reduceTorsionHom_apply, coe_reduceTorsionHom_apply] at h'
    exact Subtype.ext (reduceHom_injOn_torsion K W hn (AddSubgroup.torsionBy.nsmul_iff.mp P.2)
      (AddSubgroup.torsionBy.nsmul_iff.mp Q.2) h')
  · obtain ⟨P, hP⟩ := reduceHom_surjective K W (R : (curveRed W).Point)
    have hnP : (((n • P : E0 K W)) : (curveK K W).Point) ∈ E1 K W := by
      rw [← reduceHom_eq_zero_iff, map_nsmul, hP, AddSubgroup.torsionBy.nsmul_iff.mp R.2]
    obtain ⟨T, hT⟩ := (E1_nsmul_bijective K W hu).2 ⟨_, hnP⟩
    have hT0 : (T : (curveK K W).Point) ∈ E0 K W := E1_le_E0 K W T.2
    have hT' : n • (T : (curveK K W).Point) = ((n • P : E0 K W) : (curveK K W).Point) := by
      have := congrArg Subtype.val hT
      simpa using this
    set T' : E0 K W := ⟨T, hT0⟩
    have hTred : reduceHom K W T' = 0 := (reduceHom_eq_zero_iff K W T').mpr T.2
    refine ⟨⟨P - T', ?_⟩, Subtype.ext ?_⟩
    · rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, sub_eq_zero]
      exact Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul]; exact hT'.symm)
    · rw [coe_reduceTorsionHom_apply]
      change reduceHom K W (P - T') = _
      rw [map_sub, hP, hTred, sub_zero]
def e0TorsionEquiv {n : ℕ} (hn : (n : ResidueField 𝒪) ≠ 0) :
    AddSubgroup.torsionBy (E0 K W) n ≃+ AddSubgroup.torsionBy (curveRed W).Point n :=
  AddEquiv.ofBijective (reduceTorsionHom K W n) (reduceTorsionHom_bijective K W hn)
section Good
end Good
end
end GroundTheory.Arith.Abelian


