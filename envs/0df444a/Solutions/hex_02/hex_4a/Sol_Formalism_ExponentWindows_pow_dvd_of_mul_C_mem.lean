-- Prove2me | solution 1 for Formalism.ExponentWindows.pow_dvd_of_mul_C_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:04:02.991008+00:00
-- url     : https://prove2.me/submissions/a42acd48-2435-4bcb-bafa-d2f38c23563b

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (P₀ P₁ : PowerSeries O)
    (hs : IsSat ϖ P₀) (c K : ℕ) (δ : O)
    (hnot : P₁ ∉ Ideal.span {C (ϖ ^ (c + 1)), P₀})
    (hmem : P₁ * C δ ∈ Ideal.span {C (ϖ ^ K), P₀}) : ϖ ^ K ∣ ϖ ^ c * δ := by
  by_cases hδ : δ = 0
  · subst hδ
    simp
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ hϖ
  by_cases hle : K ≤ c + m
  · have e : ϖ ^ (c + m) = ϖ ^ K * ϖ ^ (c + m - K) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    refine ⟨ϖ ^ (c + m - K) * u, ?_⟩
    rw [show ϖ ^ c * ((u : O) * ϖ ^ m) = ϖ ^ (c + m) * u by ring, e]
    ring
  · exfalso
    apply hnot
    rw [Ideal.mem_span_pair] at hmem ⊢
    obtain ⟨a, b, hab⟩ := hmem
    obtain ⟨e, rfl⟩ : ∃ e, K = c + 1 + m + e := ⟨K - (c + 1 + m), by omega⟩
    have hu1 : C ((u⁻¹ : Oˣ) : O) * C (u : O) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hd : P₀ ∣ C (ϖ ^ m) * (P₁ - C ((u⁻¹ : Oˣ) : O) * a * C (ϖ ^ e) * C (ϖ ^ (c + 1))) := by
      refine ⟨C ((u⁻¹ : Oˣ) : O) * b, ?_⟩
      simp only [map_mul, map_pow] at hab ⊢
      linear_combination (-(C ((u⁻¹ : Oˣ) : O))) * hab - (C ϖ ^ m * P₁) * hu1
    obtain ⟨t, ht⟩ := hs m _ hd
    exact ⟨C ((u⁻¹ : Oˣ) : O) * a * C (ϖ ^ e), t, by linear_combination -ht⟩
end Formalism.ExponentWindows
