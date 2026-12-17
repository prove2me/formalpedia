-- Prove2me | solution 1 for Young.Hybrid.card_outer_fibre_le2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:11:00.466746+00:00
-- url     : https://prove2.me/submissions/a5e8a42e-2fcd-427a-a52b-6e9f1557ae47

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
import Definitions.hex_76.hex_73.Def_Young_Hybrid_Glue411
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_a0.hex_5a.Thm_Young_Hybrid_card_image_outer_left
import Theorems.hex_1d.hex_82.Thm_Young_Hybrid_card_smooth_le
import Theorems.hex_f5.hex_57.Thm_Young_Hybrid_outer_of_validInner
import Mathlib

/-!
# Summing the outer tuples (Theorem 1.5, stage E2)

* `cfgN₁_total`: `Σ_{ν, θ} N₁(o; ν, θ) = Σ_{a} Σ_{χ mod a X₁} Σ_θ ‖β_{a X₁, χ, θ}‖²` (CRT, `sum_char_split3`).
* `sum_outer_le₁`: `Σ_o Σ_a g(a X₁(o)) ≤ Σ_q C (qQ)^ε g(q)` (multiplicity (4.25)).
* `pairs_bound_total`: if each outer tuple's configurations are bounded by `B` in total, then
  `|Σ_{pairs} F| ≤ B C Q^{2ε} Σ_{q, χ, θ} ‖β_{q, χ, θ}‖²`.
-/

open Finset DirichletCharacter

namespace Young.Hybrid

variable {k : ℕ}



















end Young.Hybrid



open Finset DirichletCharacter
open Young
open Young.Hybrid
variable {k : ℕ}

open scoped Classical in
/-- **(4.25)** for the second modulus. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q q₂ : ℕ) (A B : Finset ℕ), A ⊆ Icc 1 Q → 0 ∉ B → q₂ ≠ 0 →
      (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.2 * oX₂ o = q₂) : ℝ) ≤
          C * (q₂ : ℝ) ^ ε * (Q : ℝ) ^ ε := by
  obtain ⟨C, hC, hCb⟩ := card_smooth_le hε
  refine ⟨C, hC, fun Q q₂ A B hA hB hq₂ ↦ ?_⟩
  have hA0 : 0 ∉ A := fun h ↦ by have := mem_Icc.1 (hA h); omega
  have hsub : (((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
      ∃ x, validInner A B o x ∧ x.2 * oX₂ o = q₂) ⊆ A.image fun q₁ ↦ outer q₁ q₂ := by
    intro o ho
    rw [mem_filter] at ho
    obtain ⟨ho, x, hx, hq⟩ := ho
    have := outer_of_validInner hA0 hB ho hx
    rw [hq] at this
    exact mem_image.2 ⟨x.1 * oX₁ o, hx.1, this⟩
  calc (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.2 * oX₂ o = q₂) : ℝ)
      ≤ #(A.image fun q₁ ↦ outer q₁ q₂) := by exact_mod_cast card_le_card hsub
    _ ≤ #(smoothSet q₂ Q) := by exact_mod_cast card_image_outer_left q₂ hA
    _ ≤ C * (q₂ : ℝ) ^ ε * (Q : ℝ) ^ ε := hCb q₂ Q hq₂
