-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.okbasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:08.974462+00:00
-- url     : https://prove2.me/submissions/c42fe33a-70d5-4f9a-ac82-af7f7eb9b6d3

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Theorems.hex_d2.hex_ef.Thm_GlobalTheory_K5_OkBasis_val_int
import Theorems.hex_e5.hex_be.Thm_GlobalTheory_K5_OkBasis_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (v : Valuation Ω ℝ≥0), (∀ x : Ω, v x ≤ 1 ↔ IsInt p x) → 0 < v (p : Ω) → v (p : Ω) < 1 → ∀ (d : ℕ) (e : Fin d → Ω), (∀ t, IsInt p (e t) ∧ IsAlgZp p (e t)) → ∃ (E F : ℕ) (π : Ω) (κ : Fin F → Ω) (lam : Fin d → Fin F → Fin E → ℤ_[p]), 1 ≤ E ∧ IsAlgZp p π ∧ v π ^ E = v (p : Ω) ∧ (∀ j, IsInt p (κ j) ∧ IsAlgZp p (κ j)) ∧ (∀ μ : Fin F → ℤ_[p], (∃ j, ¬ (p : ℤ_[p]) ∣ μ j) → v (∑ j, κ j * zp Ω (μ j)) = 1) ∧ ∀ t, e t = ∑ j, ∑ s : Fin E, κ j * π ^ (s : ℕ) * zp Ω (lam t j s) := by
  intro p hp Ω _ _ hc v hv h0 h1 d e he
  letI : Algebra ℤ_[p] Ω := ((algebraMap (O0 p) Ω).comp (algebraMap ℤ_[p] (O0 p))).toAlgebra
  haveI : IsScalarTower ℤ_[p] (O0 p) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hzp : ∀ z, zp Ω z = algebraMap ℤ_[p] Ω z := fun z => by
    have h : (HahnSeries.single 0 z : Lau p) = algebraMap ℤ_[p] (Lau p) z := by
      rw [HahnSeries.algebraMap_apply' ]; simp
    rw [zp, h]
    rfl
  have halg : ∀ x : Ω, IsAlgZp p x ↔ IsAlgebraic ℤ_[p] x := fun x => by
    unfold IsAlgZp IsAlgebraic
    simp only [Polynomial.aeval_map_algebraMap]
  have hle : ∀ z, v (algebraMap ℤ_[p] Ω z) ≤ 1 := fun z =>
    (hv _).2 (isIntegral_algebraMap (x := algebraMap ℤ_[p] (O0 p) z))
  have hinj : Function.Injective (algebraMap ℤ_[p] Ω) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    obtain ⟨n, hn⟩ := val_int v _ hle hz0
    rw [hz, map_zero] at hn
    exact (pow_pos h0 n).ne hn
  letI : Algebra ℚ_[p] Ω := (IsFractionRing.lift (K := ℚ_[p]) hinj).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] Ω := IsScalarTower.of_algebraMap_eq fun z =>
    (IsFractionRing.lift_algebraMap hinj z).symm
  have halg' : ∀ x : Ω, IsAlgZp p x ↔ IsAlgebraic ℚ_[p] x := fun x =>
    (halg x).trans (IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] Ω)
  let L := IntermediateField.adjoin ℚ_[p] (Set.range e)
  haveI : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨t, rfl⟩
    exact ((halg' _).1 (he t).2).isIntegral)
  have hL : ∀ x : L, IsAlgZp p (x : Ω) := fun x =>
    (halg' _).2 (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic x))
  have hf : ∀ z, ((fromInt p L z : L) : Ω) = zp Ω z := fun z =>
    (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Ω z).symm.trans (hzp z).symm
  let w : Valuation L ℝ≥0 := v.comap (algebraMap L Ω)
  have hw : ∀ x : L, w x = v (x : Ω) := fun x => rfl
  have hwp : w (p : L) = v (p : Ω) := by rw [hw]; simp
  obtain ⟨E, F, π, κ, hE, hπ, hκ, hu, hsp⟩ := exists_basis (p := p) w
    (fun z => by rw [hw, hf, hzp]; exact hle z) (hwp ▸ h0) (hwp ▸ h1)
  choose lam hlam using fun t => hsp ⟨e t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ ((hv _).2 (he t).1)
  refine ⟨E, F, π, fun j => κ j, lam, hE, hL π, by rw [← hwp, ← hπ, hw],
    fun j => ⟨(hv _).1 (hκ j), hL _⟩, fun μ hμ => ?_, fun t => ?_⟩
  · have := hu μ hμ
    rw [hw] at this
    push_cast at this
    simpa only [hf] using this
  · have := congrArg (fun x : L => (x : Ω)) (hlam t)
    push_cast at this
    simpa only [hf] using this
end GlobalTheory.K5.OkBasis
