-- Prove2me | solution 1 for GlobalTheory.UnramifiedGenerator.exists_ramification_and_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:36.195238+00:00
-- url     : https://prove2.me/submissions/c2f95b1d-2915-4287-a1a3-3f1117e176fb

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_64.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqQuotientCharpolyPow
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSeparableReduction
import Theorems.hex_2c.hex_38.Thm_GlobalTheory_UnramifiedGenerator_charpoly_map_residue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
open GlobalTheory GlobalTheory.UnramifiedGenerator
open IsLocalRing
namespace GlobalTheory.UnramifiedGenerator
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O],
    ∃ (e : ℕ) (π a : O) (u : Oˣ) (h : ℤ_[l][X]), 0 < e ∧ (l : O) = π ^ e * u ∧ h.Monic ∧
      aeval a h ∈ Ideal.span {π} ∧ e * h.natDegree = Module.finrank ℤ_[l] O ∧
      ∀ (κ : Type) [Field κ] [CharP κ l] (ψ : ℤ_[l] →+* κ), (h.map ψ).Separable ∧
        (LinearMap.charpoly (LinearMap.mulLeft ℤ_[l] a)).map ψ = (h.map ψ) ^ e := by
  intro l hl O _ _ _ _ _ _
  set k := ResidueField ℤ_[l]
  haveI : Finite k := Finite.of_equiv _ (PadicInt.residueField (p := l)).symm.toEquiv
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hl0 : (l : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  have hlm : (l : ℤ_[l]) ∈ maximalIdeal ℤ_[l] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have hl1 : algebraMap ℤ_[l] O l ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ_[l] O)).2 hl0
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl1 hπ
  have he : 0 < e := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    have h1 : IsUnit (algebraMap ℤ_[l] O l) := by rw [hu]; simp
    exact hlm (isUnit_of_map_unit _ _ h1)
  rw [mul_comm] at hu
  let pb : PowerBasis k (ResidueField O) := Field.powerBasisOfFiniteOfSeparable k (ResidueField O)
  obtain ⟨a, ha⟩ := residue_surjective pb.gen
  have hm : (minpoly k pb.gen).Monic := minpoly.monic pb.isIntegral_gen
  obtain ⟨h, hh, -, hhm⟩ := lifts_and_natDegree_eq_and_monic (f := residue ℤ_[l])
    ((mem_lifts _).2 (map_surjective _ residue_surjective _)) hm
  have hsep : (h.map (residue ℤ_[l])).Separable := by
    rw [hh]; exact Algebra.IsSeparable.isSeparable k pb.gen
  have hch : (LinearMap.charpoly (LinearMap.mulLeft ℤ_[l] a)).map (residue ℤ_[l]) =
      (h.map (residue ℤ_[l])) ^ e := by
    rw [charpoly_map_residue (l : ℤ_[l]) PadicInt.maximalIdeal_eq_span_p π hπ.ne_zero
      hπ.maximalIdeal_eq e he u hu a, hh, ha, ← charpoly_leftMulMatrix pb,
      ← LinearMap.charpoly_toMatrix _ pb.basis]
    rfl
  refine ⟨e, π, a, u, h, he, by simpa using hu, hhm, ?_, ?_, ?_⟩
  · rw [← hπ.maximalIdeal_eq, ← residue_eq_zero_iff]
    have h1 := minpoly.aeval k pb.gen
    rw [← hh, ← ha] at h1
    rw [← h1]
    exact ((aeval_algebraMap_apply (ResidueField O) a h).symm).trans
      (aeval_map_algebraMap k _ h).symm
  · have h1 := congrArg natDegree hch
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree,
      natDegree_pow, hhm.natDegree_map] at h1
    exact h1.symm
  · intro κ _ _ ψ
    have hψ : ∀ x ∈ maximalIdeal ℤ_[l], ψ x = 0 := by
      intro x hx
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      simp
    let χ : k →+* κ := Ideal.Quotient.lift _ ψ hψ
    have hχ : ψ = χ.comp (residue ℤ_[l]) := RingHom.ext fun _ => rfl
    rw [hχ, ← Polynomial.map_map, ← Polynomial.map_map, hch, Polynomial.map_pow]
    exact ⟨hsep.map, rfl⟩
end GlobalTheory.UnramifiedGenerator
