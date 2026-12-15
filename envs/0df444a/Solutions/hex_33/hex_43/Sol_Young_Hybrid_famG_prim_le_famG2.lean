-- Prove2me | solution 1 for Young.Hybrid.famG_prim_le_famG2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:21.915135+00:00
-- url     : https://prove2.me/submissions/ce6e5626-685f-45f8-81f4-32e6f44110b0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_84.hex_37.Thm_Young_Hybrid_isPrimitive_prodChar
import Theorems.hex_e5.hex_d8.Thm_Young_Hybrid_mem_moduli
import Theorems.hex_ad.hex_a7.Thm_Young_Hybrid_prodChar_apply
import Theorems.hex_37.hex_b0.Thm_Young_Hybrid_prodChar_injective
import Mathlib

/-!
# Young's norm `Δ₂` (5.8)

`Δ₂(Q, k, T, N)` sums over all `Q/2 < q ≤ Q` (no condition `(q, k) = 1`) and the primitive
characters `ψ` mod `qk`:

`Δ₂ = max_{‖α‖ = 1} ∫_{T/2 ≤ |t| ≤ T} ∑_{Q/2 < q ≤ Q} ∑*_{ψ mod qk} |∑ α_{a,b} ψ(a) \bar ψ(b) (a/b)^{it}|² dt`.

For `(q, k) = 1` the map `(χ, θ) ↦ χθ` sends pairs of primitive characters mod `q` and mod `k`
injectively to primitive characters mod `qk`, so `Δ_prim ≤ Δ₂` (`youngBound_prim_of_two`).
With `Reduction.lean`, Theorem 1.6 for `Δ₂` is what Young's Section 5 proves.
-/

open Finset MeasureTheory

namespace Young.Hybrid















theorem lam_eq_lam1_prodChar {q k : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k)
    (t : ℝ) (p : ℕ × ℕ) : lam χ θ t p = lam1 (prodChar χ θ) t p := by
  unfold lam lam1
  rw [prodChar_apply, prodChar_apply]



theorem moduli_subset_moduliAll (Q : ℝ) (k : ℕ) : moduli Q k ⊆ moduliAll Q := by
  intro q hq
  unfold moduli at hq
  unfold moduliAll
  rw [mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.1⟩





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

open scoped Classical in
theorem solution {Q N : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    famG primΘ Q k N α t ≤ famG2 Q k N α t := by
  have : NeZero k := ⟨by omega⟩
  unfold famG famG2
  refine (sum_le_sum fun q hq ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (moduli_subset_moduliAll Q k) fun q _ _ ↦ by positivity)
  obtain ⟨hq1, -, -, hqk⟩ := mem_moduli hq
  have : NeZero q := ⟨by omega⟩
  obtain ⟨G, hG⟩ : ∃ G : DirichletCharacter ℂ (q * k) → ℝ,
      G = fun ψ ↦ ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (DirichletCharacter ℂ q),
      A = (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (DirichletCharacter ℂ k),
      B = (univ : Finset (DirichletCharacter ℂ k)).filter (·.IsPrimitive) := ⟨_, rfl⟩
  have hG0 : ∀ ψ, 0 ≤ G ψ := fun ψ ↦ by rw [hG]; positivity
  rw [← hA]
  have hR : ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
      ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 =
      ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive, G ψ := by rw [hG]
  rw [hR]
  have hinj : Set.InjOn (fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ k ↦
      prodChar y.1 y.2) ((A ×ˢ B : Finset _) : Set _) := by
    intro y _ y' _ h
    obtain ⟨h1, h2⟩ := prodChar_injective hqk h
    exact Prod.ext h1 h2
  calc ∑ χ ∈ A, ∑ θ : DirichletCharacter ℂ k, ‖∑ p ∈ pairs N, α p * lamΘ primΘ χ θ t p‖ ^ 2
      = ∑ χ ∈ A, ∑ θ ∈ B, G (prodChar χ θ) := by
        refine sum_congr rfl fun χ _ ↦ ?_
        rw [hB, sum_filter]
        refine sum_congr rfl fun θ _ ↦ ?_
        unfold lamΘ primΘ
        split_ifs with h
        · rw [hG]; simp only [lam_eq_lam1_prodChar]
        · simp
    _ = ∑ y ∈ A ×ˢ B, G (prodChar y.1 y.2) :=
        (sum_product (f := fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ k ↦
          G (prodChar y.1 y.2)) A B).symm
    _ = ∑ ψ ∈ (A ×ˢ B).image (fun y ↦ prodChar y.1 y.2), G ψ := (sum_image hinj).symm
    _ ≤ ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive, G ψ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun ψ _ _ ↦ hG0 ψ
        intro ψ hψ
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hψ
        rw [mem_product, hA, hB] at hy
        exact mem_filter.2 ⟨mem_univ _,
          isPrimitive_prodChar hqk (mem_filter.1 hy.1).2 (mem_filter.1 hy.2).2⟩
