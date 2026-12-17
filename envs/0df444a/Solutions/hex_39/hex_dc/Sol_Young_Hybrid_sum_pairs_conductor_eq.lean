-- Prove2me | solution 1 for Young.Hybrid.sum_pairs_conductor_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:00.667831+00:00
-- url     : https://prove2.me/submissions/e72ba738-8b45-42a1-90a4-df0692d091e8

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Theorems.hex_7a.hex_36.Thm_Young_Hybrid_sum_cPrim_mul
import Theorems.hex_86.hex_0e.Thm_Young_Hybrid_sum_mul_changeLevel_eq_avg
import Theorems.hex_d1.hex_9f.Thm_Young_Hybrid_sum_pairs_factorsThrough
import Mathlib

/-!
# Pairs of characters with a given conductor of the quotient (Theorem 1.5, stage C)

Lemma 4.6, Corollary 4.7 and Lemma 4.9 of the paper. Write `G_q` for the characters mod `q`, and
for `r ∣ q` view `G_r ⊆ G_q` through `changeLevel`.

Instead of a transversal of `G_q / G_r`, we average over all `γ ∈ G_q` with weight `1/|G_r|`;
each pair `(χ₁, χ₂)` with `χ₁⁻¹ χ₂ ∈ G_r` arises from exactly `|G_r|` triples `(γ, ψ₁, ψ₂)`.

* `sum_pairs_factorsThrough_eq` (Lemma 4.6):
  `Σ_{χ₁⁻¹χ₂ ∈ G_r} F(χ₁, χ₂) = |G_r|⁻¹ Σ_{γ ∈ G_q} Σ_{ψ₁, ψ₂ ∈ G_r} F(γψ₁, γψ₂)`.
* `sum_pairs_conductor_eq` (Corollary 4.7): with `cond(χ₁⁻¹χ₂) = r` the right side gets the
  factor `Σ_u c_r(u) ψ₁⁻¹(u) ψ₂(u)`, which separates `ψ₁` from `ψ₂`.
* `normSq_sum_char_eq` (Lemma 4.9, (4.14)):
  `|Σ_θ b_θ|² = Σ_{k' ∣ k} |G_{k'}|⁻¹ Σ_{δ ∈ G_k} Σ_u c_{k'}(u) (Σ_{θ'} b_{δθ'} θ'(u)) conj(…)`.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

variable {q r : ℕ} [NeZero q] [NeZero r]





open scoped Classical in
/-- **Lemma 4.6** (averaged form). -/
theorem sum_pairs_factorsThrough_eq (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).FactorsThrough r), F χ₁ χ₂ =
      (Fintype.card (DirichletCharacter ℂ r) : ℂ)⁻¹ *
        ∑ γ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
          F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by
  rw [sum_pairs_factorsThrough hr, sum_mul_changeLevel_eq_avg hr]















end Young.Hybrid



open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q r : ℕ} [NeZero q] [NeZero r]

open scoped Classical in
/-- **Corollary 4.7** (separation of variables). -/
theorem solution (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor = r), F χ₁ χ₂ =
      (Fintype.card (DirichletCharacter ℂ r) : ℂ)⁻¹ *
        ∑ γ : DirichletCharacter ℂ q, ∑ u : (ZMod r)ˣ, cPrim r u *
          ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
            ψ₁⁻¹ u * ψ₂ u * F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by
  set G : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ :=
    fun χ₁ χ₂ ↦ if (χ₁⁻¹ * χ₂).conductor = r then F χ₁ χ₂ else 0
  have h1 : ∀ χ₁ : DirichletCharacter ℂ q,
      ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor = r), F χ₁ χ₂ =
      ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).FactorsThrough r), G χ₁ χ₂ := by
    intro χ₁
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun χ₂ _ ↦ ?_
    simp only [G]
    by_cases h : (χ₁⁻¹ * χ₂).conductor = r
    · have : (χ₁⁻¹ * χ₂).FactorsThrough r := by
        rw [← mem_conductorSet_iff, mem_conductorSet_iff_conductor_dvd _ hr, h]
      simp [h, this]
    · simp [h]
  rw [sum_congr rfl fun χ₁ _ ↦ h1 χ₁, sum_pairs_factorsThrough_eq hr G]
  congr 1
  refine sum_congr rfl fun γ _ ↦ ?_
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ψ₁ _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ψ₂ _ ↦ ?_
  have hq : (γ * changeLevel hr ψ₁)⁻¹ * (γ * changeLevel hr ψ₂) = changeLevel hr (ψ₁⁻¹ * ψ₂) := by
    rw [map_mul, map_inv]; group
  have hprim := sum_cPrim_mul (ψ₁⁻¹ * ψ₂)
  have h2 : ∑ u : (ZMod r)ˣ, cPrim r u * (ψ₁⁻¹ ↑u * ψ₂ ↑u *
      F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)) =
      (∑ u : (ZMod r)ˣ, cPrim r u * (ψ₁⁻¹ * ψ₂) ↑u) *
        F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by
    rw [sum_mul]; exact sum_congr rfl fun u _ ↦ by rw [MulChar.mul_apply]; ring
  rw [h2, hprim]
  simp only [G, hq, conductor_changeLevel (ψ₁⁻¹ * ψ₂) hr, ← isPrimitive_def]
  split_ifs <;> simp
