-- Prove2me | solution 1 for Young.Hybrid.sum_outer_le2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:15:59.484188+00:00
-- url     : https://prove2.me/submissions/dedc8ded-856e-4e7e-9ae6-14dc6e67afd4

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
import Theorems.hex_29.hex_36.Thm_Young_Hybrid_card_outer_fibre_le2
import Theorems.hex_b7.hex_cc.Thm_Young_Hybrid_qM_ne_zero
import Theorems.hex_be.hex_30.Thm_Young_Hybrid_qP_ne_zero
import Theorems.hex_66.hex_a4.Thm_Young_Hybrid_qR_ne_zero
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



theorem mem_validSet {Qs : Finset ℕ} {o : ℕ × ℕ × ℕ × ℕ × ℕ} {x : ℕ × ℕ}
    (hx : x ∈ validSet Qs o) : validInner Qs Qs o x := by
  classical
  unfold validSet at hx
  exact (mem_filter.1 hx).2







theorem oX₂_ne_zero {Qs : Finset ℕ} {o : ℕ × ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (Qs ×ˢ Qs).image fun x ↦ outer x.1 x.2) : oX₂ o ≠ 0 := by
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  exact mul_ne_zero (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)







end Young.Hybrid



open Finset DirichletCharacter
open Young
open Young.Hybrid
variable {k : ℕ}

open scoped Classical in
/-- **Summing over the outer tuples, side 2.** -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ) (Qs : Finset ℕ), Qs ⊆ Icc 1 Q → ∀ G : ℕ → ℝ, (∀ q, 0 ≤ G q) →
      ∑ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2),
        ∑ a ∈ (validSet Qs o).image Prod.snd, G (a * oX₂ o) ≤
      C * (Q : ℝ) ^ (2 * ε) * ∑ q ∈ Qs, G q := by
  obtain ⟨C, hC, hCb⟩ := card_outer_fibre_le2 hε
  refine ⟨C, hC, fun Q Qs hQs G hG ↦ ?_⟩
  have h0 : 0 ∉ Qs := fun h ↦ by have := mem_Icc.1 (hQs h); omega
  set O := (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2)
  have step1 : ∀ o ∈ O, ∑ a ∈ (validSet Qs o).image Prod.snd, G (a * oX₂ o) =
      ∑ q ∈ Qs, if (∃ x, validInner Qs Qs o x ∧ x.2 * oX₂ o = q) ∧
        q ∈ ((validSet Qs o).image Prod.snd).image (· * oX₂ o) then G q else 0 := by
    intro o ho
    rw [← sum_image (f := G) (g := (· * oX₂ o)) fun a _ b _ h ↦
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (oX₂_ne_zero ho)) h]
    rw [← sum_filter]
    refine sum_subset (fun q hq ↦ ?_) (fun q hq hq' ↦ ?_)
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      have hv := mem_validSet hx
      exact mem_filter.2 ⟨hv.2.1, ⟨x, hv, rfl⟩, hq⟩
    · exact absurd (mem_filter.1 hq).2.2 hq'
  calc ∑ o ∈ O, ∑ a ∈ (validSet Qs o).image Prod.snd, G (a * oX₂ o)
      ≤ ∑ o ∈ O, ∑ q ∈ Qs, if ∃ x, validInner Qs Qs o x ∧ x.2 * oX₂ o = q then G q else 0 := by
        refine sum_le_sum fun o ho ↦ ?_
        rw [step1 o ho]
        refine sum_le_sum fun q _ ↦ ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact hG q
        · exact le_rfl
    _ = ∑ q ∈ Qs, (#(O.filter fun o ↦ ∃ x, validInner Qs Qs o x ∧ x.2 * oX₂ o = q) : ℝ) * G q := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Qs, C * (Q : ℝ) ^ (2 * ε) * G q := by
        refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (hG q)
        have hq1 := mem_Icc.1 (hQs hq)
        refine (hCb Q q Qs Qs hQs h0 (by omega)).trans ?_
        have : (q : ℝ) ^ ε ≤ (Q : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq1.2) hε.le
        rw [mul_assoc, show (2 * ε) = ε + ε by ring,
          Real.rpow_add (by have : (1 : ℝ) ≤ Q := by exact_mod_cast hq1.1.trans hq1.2
                            linarith)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity))
          (by linarith)
    _ = _ := by rw [mul_sum]
