-- Prove2me | solution 1 for Young.Hybrid.bilForm_base_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:31:03.413557+00:00
-- url     : https://prove2.me/submissions/3f0c7501-22a6-408f-b913-6fa1c4c82c51

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_8d.hex_5f.Def_Young_Hybrid_E1Fam
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_55.hex_fd.Def_Young_Hybrid_STrunc
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2c.hex_b4.Def_Young_Hybrid_Tail
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_df.hex_6f.Thm_Young_Hybrid_bilForm_base
import Mathlib

/-!
# Truncating the dual quadratic form (Theorem 1.5, stage E2)

* `bilForm_base'`: `bilForm` of `Σ_c f(j₁, j₂, c) \bar Λ₁ Λ₂` (weights depending on the indices).
* `SideSieve.split`: a side sieve for a family from side sieves for the two halves of a split
  (used for the parity split).
* `trunc_le`: `Σ_{(a,b) ∈ pairs N} |A(a,b)|² ≤ S_∞ - S_{≤Y}`, where
  `S_∞ = Σ_{m,n ≥ 1} w(mn/N) |A(m,n)|²` and `S_{≤Y} = Σ_{(a,b) coprime, ab ≤ Y} Σ_{g ≥ 1}
  w(g²ab/N) |A(ga, gb)|²`, for `Y < N/2` (`w ≥ 1` on `[1/2, 1]`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}











end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}

theorem solution {κ : Type*} (P : Finset κ) (f : ι₁ → ι₂ → κ → ℂ) {Λ₁ : ι₁ → ℝ → κ → ℂ}
    {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
    (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
    (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
    bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f j₁ j₂ c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c)) β₁ β₂ =
      ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, ∑ c ∈ P, f j₁ j₂ c *
        (conj (∫ t, β₁ j₁ t * Λ₁ j₁ t c) * ∫ t, β₂ j₂ t * Λ₂ j₂ t c) := by
  unfold bilForm
  refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
  have := bilForm_base (J₁ := {j₁}) (J₂ := {j₂}) P (f j₁ j₂) hΛ₁ hΛ₂ h₁ h₂
  simpa only [bilForm, sideSum, sum_singleton] using this
