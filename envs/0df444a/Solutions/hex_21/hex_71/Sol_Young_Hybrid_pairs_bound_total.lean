-- Prove2me | solution 1 for Young.Hybrid.pairs_bound_total
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:21:44.985838+00:00
-- url     : https://prove2.me/submissions/d4ce9e7e-cf80-4699-b71c-2c73a0b8501d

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
import Theorems.hex_13.hex_74.Thm_Young_Hybrid_cfgN1_nonneg
import Theorems.hex_44.hex_28.Thm_Young_Hybrid_cfgN2_nonneg
import Theorems.hex_8c.hex_8f.Thm_Young_Hybrid_coprime_outer_R
import Theorems.hex_93.hex_59.Thm_Young_Hybrid_coprime_outer_R_prime
import Theorems.hex_6a.hex_83.Thm_Young_Hybrid_pairs_bound
import Theorems.hex_db.hex_83.Thm_Young_Hybrid_pull2
import Theorems.hex_b7.hex_cc.Thm_Young_Hybrid_qM_ne_zero
import Theorems.hex_be.hex_30.Thm_Young_Hybrid_qP_ne_zero
import Theorems.hex_66.hex_a4.Thm_Young_Hybrid_qR_ne_zero
import Theorems.hex_68.hex_fd.Thm_Young_Hybrid_sum_char_split3
import Theorems.hex_3c.hex_af.Thm_Young_Hybrid_sum_outer_le1
import Theorems.hex_39.hex_05.Thm_Young_Hybrid_sum_outer_le2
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

theorem cfgN₁_total {Qs : Finset ℕ} (h0 : 0 ∉ Qs) {o : ℕ × ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (Qs ×ˢ Qs).image fun x ↦ outer x.1 x.2)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    ∑ ν, ∑ θ, cfgN₁ Qs o nrm ν θ = ∑ a ∈ (validSet Qs o).image Prod.fst,
      ∑ χ : DirichletCharacter ℂ (a * oX₁ o), ∑ θ, nrm (a * oX₁ o) χ θ ^ 2 := by
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  unfold cfgN₁
  refine ((sum_congr rfl fun ν _ ↦ sum_comm).trans sum_comm).trans ?_
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
  have hv := mem_validSet hx
  have hx1 : x.1 ≠ 0 := fun h ↦ h0 (by have := hv.1; rw [h, zero_mul] at this; exact this)
  have hc : Nat.Coprime x.1 ((qP q₁ q₂ * qM q₁ q₂) * qR q₁ q₂) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hv.2.2.1
  have := sum_char_split3 hx1 (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _) hc
    (coprime_outer_R q₁ q₂) (fun χ ↦ ∑ θ : DirichletCharacter ℂ k,
      nrm (x.1 * oX₁ (outer q₁ q₂)) χ θ ^ 2)
  refine Eq.trans ?_ this.symm
  exact ((sum_congr rfl fun ν _ ↦ pull2 _ _ _ _).trans (pull2 _ _ _ _))

theorem cfgN₂_total {Qs : Finset ℕ} (h0 : 0 ∉ Qs) {o : ℕ × ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (Qs ×ˢ Qs).image fun x ↦ outer x.1 x.2)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    ∑ ν, ∑ θ, cfgN₂ Qs o nrm ν θ = ∑ b ∈ (validSet Qs o).image Prod.snd,
      ∑ χ : DirichletCharacter ℂ (b * oX₂ o), ∑ θ, nrm (b * oX₂ o) χ θ ^ 2 := by
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  unfold cfgN₂
  refine ((sum_congr rfl fun ν _ ↦ sum_comm).trans sum_comm).trans ?_
  refine sum_congr rfl fun b hb ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
  have hv := mem_validSet hx
  have hx2 : x.2 ≠ 0 := fun h ↦ h0 (by have := hv.2.1; rw [h, zero_mul] at this; exact this)
  have hc : Nat.Coprime x.2 ((qP q₂ q₁ * qM q₂ q₁) * qR q₁ q₂) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hv.2.2.2.1
  have := sum_char_split3 hx2 (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _) hc
    (coprime_outer_R_prime q₁ q₂) (fun χ ↦ ∑ θ : DirichletCharacter ℂ k,
      nrm (x.2 * oX₂ (outer q₁ q₂)) χ θ ^ 2)
  refine Eq.trans ?_ this.symm
  exact ((sum_congr rfl fun ν _ ↦ pull2 _ _ _ _).trans (pull2 _ _ _ _))











end Young.Hybrid



open Finset DirichletCharacter
open Young
open Young.Hybrid
variable {k : ℕ}

set_option maxHeartbeats 1600000 in
/-- **All pairs, with the outer tuples summed.** -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ) (Qs : Finset ℕ), Qs ⊆ Icc 1 Q → (hk : k ≠ 0) →
      ∀ (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
        (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
      (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
      (Bc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ → ℝ) (B : ℝ),
      (∀ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2), CfgBound Qs o F nrm (Bc o)) →
      (∀ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2),
        ∑ r' ∈ o.2.2.2.2.divisors, ∑ k' ∈ k.divisors,
          (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k' ≤ B) →
      ‖∑ q₁ ∈ Qs, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
        ∑ q₂ ∈ Qs, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
          F q₁ χ₁ θ₁ q₂ χ₂ θ₂‖ ≤
        B * (C * (Q : ℝ) ^ (2 * ε)) * ∑ q ∈ Qs, ∑ χ : DirichletCharacter ℂ q,
          ∑ θ : DirichletCharacter ℂ k, nrm q χ θ ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := sum_outer_le1 hε
  obtain ⟨C₂, hC₂, h₂⟩ := sum_outer_le2 hε
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun Q Qs hQs hk F nrm Bc B hB hBs ↦ ?_⟩
  have h0 : 0 ∉ Qs := fun h ↦ by have := mem_Icc.1 (hQs h); omega
  set O := (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2)
  set W := ∑ q ∈ Qs, ∑ χ : DirichletCharacter ℂ q, ∑ θ : DirichletCharacter ℂ k, nrm q χ θ ^ 2
  have hW : 0 ≤ W := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG : ∀ q, 0 ≤ ∑ χ : DirichletCharacter ℂ q, ∑ θ : DirichletCharacter ℂ k, nrm q χ θ ^ 2 :=
    fun q ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  set n₁ : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun o ↦ ∑ ν, ∑ θ, cfgN₁ Qs o nrm ν θ
  set n₂ : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun o ↦ ∑ ν, ∑ θ, cfgN₂ Qs o nrm ν θ
  have hn₁ : ∀ o, 0 ≤ n₁ o := fun o ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    cfgN1_nonneg _ _ _ _ _
  have hn₂ : ∀ o, 0 ≤ n₂ o := fun o ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    cfgN2_nonneg _ _ _ _ _
  have main := pairs_bound hk Qs h0 F nrm Bc hB
  rcases O.eq_empty_or_nonempty with hO | ⟨o₀, ho₀⟩
  · have : Qs = ∅ := by
      by_contra h
      obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 h
      have : (fun x : ℕ × ℕ ↦ outer x.1 x.2) (q, q) ∈ O :=
        mem_image_of_mem _ (mem_product.2 ⟨hq, hq⟩)
      rw [hO] at this; exact absurd this (notMem_empty _)
    clear main
    subst this
    simp only [W, sum_empty, mul_zero, norm_zero, le_refl]
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ (hBs o₀ ho₀)
    refine sum_nonneg fun r' hr ↦ sum_nonneg fun k' hk' ↦ ?_
    have := (hB o₀ ho₀ r' hr k' hk').1
    positivity
  have hsq : ∀ o, Real.sqrt (n₁ o) * Real.sqrt (n₂ o) ≤ (n₁ o + n₂ o) / 2 := fun o ↦ by
    nlinarith [sq_nonneg (Real.sqrt (n₁ o) - Real.sqrt (n₂ o)), Real.sq_sqrt (hn₁ o),
      Real.sq_sqrt (hn₂ o)]
  have hs₁ : ∑ o ∈ O, n₁ o ≤ C₁ * (Q : ℝ) ^ (2 * ε) * W := by
    rw [sum_congr rfl fun o ho ↦ cfgN₁_total h0 ho nrm]
    exact h₁ Q Qs hQs _ hG
  have hs₂ : ∑ o ∈ O, n₂ o ≤ C₂ * (Q : ℝ) ^ (2 * ε) * W := by
    rw [sum_congr rfl fun o ho ↦ cfgN₂_total h0 ho nrm]
    exact h₂ Q Qs hQs _ hG
  have hQ : 0 ≤ (Q : ℝ) ^ (2 * ε) := by positivity
  refine main.trans ?_
  calc ∑ o ∈ O, ∑ r' ∈ o.2.2.2.2.divisors, ∑ k' ∈ k.divisors,
        (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k' * Real.sqrt (n₁ o) * Real.sqrt (n₂ o)
      = ∑ o ∈ O, (∑ r' ∈ o.2.2.2.2.divisors, ∑ k' ∈ k.divisors,
          (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k') *
            (Real.sqrt (n₁ o) * Real.sqrt (n₂ o)) := by
        refine sum_congr rfl fun o _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun r' _ ↦ ?_
        rw [sum_mul]
        exact sum_congr rfl fun k' _ ↦ by ring
    _ ≤ ∑ o ∈ O, B * ((n₁ o + n₂ o) / 2) := by
        refine sum_le_sum fun o ho ↦ ?_
        exact mul_le_mul (hBs o ho) (hsq o) (by positivity) hB0
    _ = B / 2 * (∑ o ∈ O, n₁ o + ∑ o ∈ O, n₂ o) := by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun o _ ↦ by ring
    _ ≤ B / 2 * (C₁ * (Q : ℝ) ^ (2 * ε) * W + C₂ * (Q : ℝ) ^ (2 * ε) * W) :=
        mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) (by positivity)
    _ ≤ B / 2 * (max C₁ C₂ * (Q : ℝ) ^ (2 * ε) * W + max C₁ C₂ * (Q : ℝ) ^ (2 * ε) * W) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring
