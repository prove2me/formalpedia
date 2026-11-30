-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.base_facts_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:09:32.084678+00:00
-- url     : https://prove2.me/submissions/c85156af-d365-446a-92c1-eb3415da9c69

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Theorems.hex_37.hex_6f.Thm_Formalism_RepresentationBoundsCohomology_N1_q_mod
import Theorems.hex_b9.hex_b8.Thm_Formalism_RepresentationBoundsCohomology_N1_HidaSetting_iterate_phi_s_pi_eq_X_mul_Q


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : BaseFacts := by
  intro O A _ _ _ S
  have hX1 : ∃ t : A, S.X = S.π * t := by
    rw [S.X_eq, HidaSetting.ε, HidaSetting.one_add_pow_sub_one]
    exact ⟨_, rfl⟩
  obtain ⟨t₂, hQ⟩ : ∃ t : A, S.Q = (S.ℓ : A) + S.X * t := q_mod S.X S.ℓ S.hℓ.pos
  set n : ℕ := S.ℓ ^ (S.s - 1) with hn
  have hnpos : 0 < n := pow_pos S.hℓ.pos _
  set c : A := algebraMap O A S.c₀ with hc
  set w : A := c + S.X * S.Q * S.c₁ with hw
  set σ : A := ∑ k ∈ range n, ((n.choose (k + 1) : ℕ) : A) * (S.X * S.Q * w) ^ k with hσdef
  obtain ⟨t₁, hσ⟩ : ∃ t : A, σ = (n : A) + (S.X * S.Q * w) * t := q_mod _ n hnpos
  have hε : S.ε ^ n = 1 + S.X := by rw [S.X_eq]; ring
  have hγε : S.γ S.ε = S.ε * (1 + S.X * S.Q * w) := by
    have := S.γπ
    rw [S.iterate_phi_s_pi_eq_X_mul_Q] at this
    exact this
  have hγX : S.γ S.X = (1 + S.X) * (1 + S.X * S.Q * w * σ) - 1 := by
    have h1 : (1 + S.X * S.Q * w) ^ n = 1 + S.X * S.Q * w * σ := by
      have := HidaSetting.one_add_pow_sub_one (S.X * S.Q * w) n
      rw [← hσdef] at this
      rw [← this]; ring
    conv_lhs => rw [S.X_eq]
    rw [map_sub, map_pow, map_one, hγε, mul_pow, h1, ← hn, hε]
  have hpow : (S.ℓ : A) ^ S.s = (S.ℓ : A) * (n : A) := by
    have : S.s = (S.s - 1) + 1 := by have := S.hs; omega
    rw [hn, Nat.cast_pow]
    conv_lhs => rw [this]
    rw [pow_succ']
  have hu : algebraMap O A S.u = 1 + (S.ℓ : A) ^ S.s * c := by
    simp [HidaSetting.u, hc]
  have h5 : S.γ S.X - S.X = S.X * S.Q * ((1 + S.X) * w * σ) := by
    rw [hγX]; ring
  refine ⟨hX1, ⟨t₂, hQ⟩, S.φ_X, ?_, ⟨_, h5⟩, ?_⟩
  · refine ⟨t₂ * (1 + S.X) * w * σ + (S.ℓ : A) * w * σ + (S.ℓ : A) * (S.Q * S.c₁) * σ +
      (S.ℓ : A) * c * (S.Q * w * t₁), ?_⟩
    rw [hγX, hu]
    linear_combination S.X * (1 + S.X) * w * σ * hQ + S.X * (S.ℓ : A) * c * hσ - S.X * c * hpow +
      S.X * (S.ℓ : A) * σ * hw
  · have hdvd : (S.γ S.X - S.X) ∣ (S.γ S.Q - S.Q) := by
      rw [HidaSetting.Q, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro k _
      rw [map_mul, map_natCast, map_pow, ← mul_sub]
      exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ k) _
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨(1 + S.X) * w * σ * r, ?_, ?_⟩
    · rw [h5] at hr
      linear_combination hr
    · intro hrad
      obtain ⟨t₀, ht₀⟩ := hX1
      have := (Ideal.mem_jacobson_bot.1 hrad) (t₀ * ((1 + S.X) * w * σ * r))
      rw [add_comm, ← mul_assoc, ← ht₀] at this
      exact this
end Formalism.RepresentationBoundsCohomology.N1
