-- Prove2me | solution 1 for GlobalTheory.LthPowRed.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:17:07.635559+00:00
-- url     : https://prove2.me/submissions/ec17d5cf-a505-4a86-88f1-8e03a7df11d0

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_LthPowRed_exists_comap_eq
import Theorems.hex_b5.hex_ca.Thm_GlobalTheory_LthPowRed_mem_nonunits_iff_of_mem_iff
import Theorems.hex_ad.hex_fb.Thm_GlobalTheory_LthPowRed_val_eq_one_iff
import Theorems.hex_d2.hex_41.Thm_GlobalTheory_LthPowRed_val_eq_one_iff_of_mem_iff
import Theorems.hex_7e.hex_93.Thm_GlobalTheory_LthPowRed_val_eq_one_of_pow
import Theorems.hex_2a.hex_d5.Thm_GlobalTheory_LthPowRed_not_both_nonunits
import Theorems.hex_17.hex_a6.Thm_GlobalTheory_LthPowRed_natCast_mem_nonunits_of_primitive
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial
namespace GlobalTheory.LthPowRed
theorem _root_.solution {F K L : Type} [Field F] [IsAlgClosed F] [Field K] [Field L] [Algebra F K] [Algebra K L]
    [Algebra F L] [IsScalarTower F K L] (t : K) {l : ℕ} (hl : l.Prime) {ζ₀ : F}
    (hζ₀ : IsPrimitiveRoot ζ₀ l) (s : K) (θ : L) (hθ : θ ^ l = algebraMap K L s) (τ : L →ₐ[K] L)
    (hτ : τ θ = algebraMap F L ζ₀ * θ) (V : ValuationSubring F) {q : ℕ} (hq : q.Prime) (hql : q ≠ l)
    (hqV : (q : F) ∈ V.nonunits)
    (huniq : ∀ W₁ W₂ : ValuationSubring L, GaussOver V (algebraMap K L t) W₁ →
      GaussOver V (algebraMap K L t) W₂ → W₁ = W₂)
    (W : ValuationSubring K) (hW : GaussOver V t W) (h : K) (c : F) (hc0 : c ≠ 0) (hcV : c ∈ V)
    (hciV : c⁻¹ ∈ V) : ¬ W.valuation (s * h ^ l - algebraMap F K c) < 1 := by
  intro hlt
  obtain ⟨W', hW'⟩ := exists_comap_eq (algebraMap K L) W
  have hKL : ∀ y : K, algebraMap K L y ∈ W' ↔ y ∈ W := fun y => by
    rw [← hW', ValuationSubring.mem_comap]
  have hFL : ∀ a : F, algebraMap F L a ∈ W' ↔ a ∈ V := fun a => by
    rw [IsScalarTower.algebraMap_apply F K L, hKL]; exact hW.1 a
  have hG' : GaussOver V (algebraMap K L t) W' := by
    refine ⟨hFL, fun P h1 h2 => ?_⟩
    rw [Polynomial.aeval_algebraMap_apply, val_eq_one_iff_of_mem_iff (algebraMap K L) hKL]
    exact hW.2 P h1 h2
  have hτK : ∀ y : K, τ (algebraMap K L y) = algebraMap K L y := τ.commutes
  have hτF : ∀ a : F, τ (algebraMap F L a) = algebraMap F L a := fun a => by
    rw [IsScalarTower.algebraMap_apply F K L, hτK]
  set W'' := W'.comap (τ : L →+* L) with hW''
  have hτmem : ∀ y : L, (τ : L →+* L) y ∈ W' ↔ y ∈ W'' := fun y => by
    rw [hW'', ValuationSubring.mem_comap]
  have hKL'' : ∀ y : K, algebraMap K L y ∈ W'' ↔ y ∈ W := fun y => by
    rw [← hτmem]; simp only [AlgHom.coe_toRingHom]; rw [hτK, hKL]
  have hG'' : GaussOver V (algebraMap K L t) W'' := by
    refine ⟨fun a => ?_, fun P h1 h2 => ?_⟩
    · rw [IsScalarTower.algebraMap_apply F K L, hKL'']; exact hW.1 a
    · rw [Polynomial.aeval_algebraMap_apply, val_eq_one_iff_of_mem_iff (algebraMap K L) hKL'']
      exact hW.2 P h1 h2
  have hEq : W'' = W' := huniq _ _ hG'' hG'
  have hτnon : ∀ x : L, x ∈ W'.nonunits → τ x ∈ W'.nonunits := by
    intro x hx
    rw [← hEq] at hx
    exact (mem_nonunits_iff_of_mem_iff (τ : L →+* L) hτmem x).2 hx
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hl.pos
  have hcval : V.valuation c = 1 := by
    rw [val_eq_one_iff, ValuationSubring.mem_nonunits_iff_or]
    push_neg
    exact ⟨hcV, hc0, hciV⟩
  have hcW : W'.valuation (algebraMap F L c) = 1 :=
    (val_eq_one_iff_of_mem_iff (algebraMap F L) hFL c).2 hcval
  have hζW : W'.valuation (algebraMap F L ζ₀) = 1 :=
    val_eq_one_of_pow W' hl.ne_zero (by rw [← map_pow, hζ₀.pow_eq_one, map_one, map_one])
  have hcL0 : algebraMap F L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hdl : (algebraMap F L d) ^ l = algebraMap F L c := by rw [← map_pow, hd]
  set x := θ * algebraMap K L h with hx
  set y := x * (algebraMap F L d)⁻¹ with hy
  have hxl : x ^ l - algebraMap F L c = algebraMap K L (s * h ^ l - algebraMap F K c) := by
    rw [hx, mul_pow, hθ, map_sub, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  have hx1 : W'.valuation (x ^ l - algebraMap F L c) < 1 := by
    rw [hxl, ← ValuationSubring.mem_nonunits_iff, mem_nonunits_iff_of_mem_iff (algebraMap K L) hKL,
      ValuationSubring.mem_nonunits_iff]
    exact hlt
  have hy1 : W'.valuation (y ^ l - 1) < 1 := by
    have : y ^ l - 1 = (x ^ l - algebraMap F L c) * (algebraMap F L c)⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hcL0, hy, mul_pow, inv_pow, hdl]
    rw [this, map_mul, map_inv₀, hcW, inv_one, mul_one]
    exact hx1
  have hprod : y ^ l - 1 = ∏ ζ ∈ nthRootsFinset l (1 : F), (y - algebraMap F L ζ) := by
    have := congrArg (Polynomial.aeval y) (X_pow_sub_one_eq_prod hl.pos hζ₀)
    simpa [map_prod] using this
  obtain ⟨ζ, hζm, hζ⟩ : ∃ ζ ∈ nthRootsFinset l (1 : F), W'.valuation (y - algebraMap F L ζ) < 1 := by
    by_contra hne
    push_neg at hne
    have : 1 ≤ W'.valuation (y ^ l - 1) := by
      rw [hprod, map_prod]; exact Finset.one_le_prod' hne
    exact absurd hy1 (not_lt.2 this)
  have hζpow : ζ ^ l = 1 := (mem_nthRootsFinset hl.pos _).1 hζm
  have hτy : τ y = algebraMap F L ζ₀ * y := by
    rw [hy, hx, map_mul, map_mul, map_inv₀, hτ, hτK, hτF]; ring
  have h2 : W'.valuation (algebraMap F L ζ₀ * y - algebraMap F L ζ) < 1 := by
    have := hτnon _ ((ValuationSubring.mem_nonunits_iff _).2 hζ)
    rw [map_sub, hτy, hτF, ValuationSubring.mem_nonunits_iff] at this
    exact this
  have h3 : W'.valuation (algebraMap F L ζ₀ * y - algebraMap F L ζ₀ * algebraMap F L ζ) < 1 := by
    rw [← mul_sub, map_mul, hζW, one_mul]; exact hζ
  have h4 : W'.valuation (algebraMap F L (ζ * (ζ₀ - 1))) < 1 := by
    have : algebraMap F L (ζ * (ζ₀ - 1)) = (algebraMap F L ζ₀ * y - algebraMap F L ζ) -
        (algebraMap F L ζ₀ * y - algebraMap F L ζ₀ * algebraMap F L ζ) := by
      simp only [map_mul, map_sub, map_one]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h3)
  have hζ1 : W'.valuation (algebraMap F L ζ) = 1 :=
    val_eq_one_of_pow W' hl.ne_zero (by rw [← map_pow, hζpow, map_one, map_one])
  have h5 : W'.valuation (algebraMap F L (ζ₀ - 1)) < 1 := by
    rw [map_mul, map_mul, hζ1, one_mul] at h4; exact h4
  have h6 : ζ₀ - 1 ∈ V.nonunits := by
    rw [← mem_nonunits_iff_of_mem_iff (algebraMap F L) hFL, ValuationSubring.mem_nonunits_iff]
    exact h5
  exact not_both_nonunits V hq hl hql hqV (natCast_mem_nonunits_of_primitive V hl.one_lt hζ₀ h6)
end GlobalTheory.LthPowRed
