-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.shapiro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:56:03.468319+00:00
-- url     : https://prove2.me/submissions/fd6193bf-cbd6-49de-9353-13e87e35ee5e

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_d1.hex_6c.Thm_GlobalTheory_Glue_CorShap_cg_refl
import Theorems.hex_b5.hex_2f.Thm_GlobalTheory_Glue_CorShap_cg_symm
import Theorems.hex_4d.hex_33.Thm_GlobalTheory_Glue_CorShap_cg_trans
import Theorems.hex_5c.hex_eb.Thm_GlobalTheory_Glue_CorShap_cg_add
import Theorems.hex_a0.hex_65.Thm_GlobalTheory_Glue_CorShap_cg_sub
import Theorems.hex_0c.hex_d9.Thm_GlobalTheory_Glue_CorShap_cg_congr
import Theorems.hex_79.hex_2b.Thm_GlobalTheory_Glue_CorShap_cg_sum
import Theorems.hex_e3.hex_bd.Thm_GlobalTheory_Glue_CorShap_cg_map
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_Glue_CorShap_stab_mul
import Theorems.hex_e6.hex_7d.Thm_GlobalTheory_Glue_CorShap_stab_inv
import Theorems.hex_19.hex_a1.Thm_GlobalTheory_Glue_CorShap_stab_pow
import Theorems.hex_47.hex_63.Thm_GlobalTheory_Glue_CorShap_sum_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {l n : ℕ}
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution {G : Type} [CommGroup G] (χ : (Ω ≃ₐ[ℚ] Ω) →* G) (z : (Ω ≃ₐ[ℚ] Ω) → G → Ω)
    (hz : ∀ s t, Stab A s → Stab A t → ∀ x, CgA A l n (z (s * t) x) (z s x + s (z t (x * (χ s)⁻¹))))
    (g s : Ω ≃ₐ[ℚ] Ω) (hg : Stab A g) (hs : Stab A s) (N j : ℕ) (hj : j < N) (ξ : Ω) (w : ℕ → Ω)
    (hx : ∀ k < N, χ g ^ k * (χ s)⁻¹ = χ g ^ ((k + N - j) % N))
    (h1 : ∀ k < N, CgA A l n (z ((g ^ k)⁻¹ * s * g ^ ((k + N - j) % N)) 1)
      (((g ^ k)⁻¹ * s * g ^ ((k + N - j) % N)) ξ - ξ + w k)) :
    CgA A l n (∑ k ∈ Finset.range N, z s (χ g ^ k))
      (s (∑ k ∈ Finset.range N, ((g ^ k) ξ - z (g ^ k) (χ g ^ k))) - (∑ k ∈ Finset.range N, ((g ^ k) ξ - z (g ^ k) (χ g ^ k))) +
        ∑ k ∈ Finset.range N, (g ^ k) (w k)) := by
  nth_rewrite 1 [← sum_shift N j hj (fun k => (g ^ k) ξ - z (g ^ k) (χ g ^ k))]
  rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine cg_sum _ _ _ fun k hk => ?_
  replace hk := Finset.mem_range.1 hk
  have a1 := hz s _ hs (stab_pow hg ((k + N - j) % N)) (χ g ^ k)
  have a2 := hz _ _ (stab_pow hg k) (stab_mul (stab_mul (stab_inv (stab_pow hg k)) hs) (stab_pow hg ((k + N - j) % N))) (χ g ^ k)
  have a3 := cg_map (stab_pow hg k) (h1 k hk)
  have e : g ^ k * ((g ^ k)⁻¹ * s * g ^ ((k + N - j) % N)) = s * g ^ ((k + N - j) % N) := by group
  rw [map_add, map_sub, ← AlgEquiv.mul_apply (g ^ k) (_ * _), e, AlgEquiv.mul_apply] at a3
  rw [e, map_pow, mul_inv_cancel] at a2
  rw [hx k hk] at a1
  have a4 := cg_sub (cg_trans (cg_symm a1) (cg_trans a2 (cg_add (cg_refl _) a3)))
    (cg_refl (s (z (g ^ ((k + N - j) % N)) (χ g ^ ((k + N - j) % N)))))
  refine cg_congr a4 (by ring) ?_
  rw [map_sub]; ring
end GlobalTheory.Glue.CorShap
