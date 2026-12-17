-- Prove2me | solution 1 for Young.Hybrid.pair_step
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:04:17.373873+00:00
-- url     : https://prove2.me/submissions/a176d5dc-a0fb-4d68-8727-5889ef2eea43

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_68.hex_fd.Thm_Young_Hybrid_sum_char_split3
import Theorems.hex_97.hex_d8.Thm_Young_Hybrid_sum_pairs_decomp
import Mathlib

/-!
# Lemma 4.11: re-indexing pairs of characters of varying moduli (Theorem 1.5, stage C)

For moduli `q₁, q₂` with outer tuple `o = (q₁⁺, q₁⁻, q₂⁺, q₂⁻, R)` (Definition 4.10, `QSplit`)
we have `qᵢ = aᵢ Xᵢ` with `X₁ = (q₁⁺q₁⁻) R`. A character mod `q₁` splits (CRT) as
`χ₁' ζ₁ ν₁` with `χ₁'` mod `a₁`, `ζ₁` mod `q₁⁺q₁⁻` and `ν₁` mod `R`. The pair `(ν₁, ν₂)` of
characters mod `R` is then decomposed by the conductor `r'` of `ν₁⁻¹ν₂` (`pairAvgD`), and so is the
pair `(θ₁, θ₂)` of characters mod `k`.

`sum_pairs_lemma411` is the resulting identity for an arbitrary kernel `F`.
-/

open Finset DirichletCharacter

namespace Young.Hybrid



theorem sum_pairs_decompD {R : ℕ} (hR : R ≠ 0)
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) :
    ∑ χ₁, ∑ χ₂, H χ₁ χ₂ = ∑ r' ∈ R.divisors.attach, pairAvgD R H r' r'.2 := by
  haveI : NeZero R := ⟨hR⟩
  exact sum_pairs_decomp H











end Young.Hybrid



open Finset DirichletCharacter
open Young
open Young.Hybrid

/-- One outer tuple of Lemma 4.11, with the levels written out. -/
theorem solution (k : ℕ) (hk : k ≠ 0) {P₁ P₂ R a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hR : R ≠ 0)
    (h₁ : Nat.Coprime a (P₁ * R)) (h₂ : Nat.Coprime b (P₂ * R)) (h₁' : Nat.Coprime P₁ R)
    (h₂' : Nat.Coprime P₂ R)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ) :
    ∑ χ₁ : DirichletCharacter ℂ (a * (P₁ * R)), ∑ χ₂ : DirichletCharacter ℂ (b * (P₂ * R)),
        ∑ θ₁ : DirichletCharacter ℂ k, ∑ θ₂ : DirichletCharacter ℂ k,
          F (a * (P₁ * R)) χ₁ θ₁ (b * (P₂ * R)) χ₂ θ₂ =
      ∑ χ₁' : DirichletCharacter ℂ a, ∑ ζ₁ : DirichletCharacter ℂ P₁,
        ∑ χ₂' : DirichletCharacter ℂ b, ∑ ζ₂ : DirichletCharacter ℂ P₂,
          ∑ r' ∈ R.divisors.attach, pairAvgD R (fun ν₁ ν₂ ↦
            ∑ k' ∈ k.divisors.attach, pairAvgD k (fun θ₁ θ₂ ↦
              F (a * (P₁ * R)) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
                (b * (P₂ * R)) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂) k' k'.2) r' r'.2 := by
  rw [sum_char_split3 ha hP₁ hR h₁ h₁']
  refine sum_congr rfl fun χ₁' _ ↦ sum_congr rfl fun ζ₁ _ ↦ ?_
  simp_rw [sum_char_split3 hb hP₂ hR h₂ h₂']
  -- `Σ_{ν₁} Σ_{χ₂'} Σ_{ζ₂} Σ_{ν₂} ↦ Σ_{χ₂'} Σ_{ζ₂} Σ_{ν₁} Σ_{ν₂}`
  rw [sum_comm]
  refine sum_congr rfl fun χ₂' _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun ζ₂ _ ↦ ?_
  rw [sum_pairs_decompD hR]
  refine sum_congr rfl fun r' _ ↦ ?_
  congr 1
  funext ν₁ ν₂
  rw [sum_pairs_decompD hk]
