-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_pointG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:16:07.741155+00:00
-- url     : https://prove2.me/submissions/9290607f-55b5-4610-bd66-56ea11349f9d

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
import Theorems.hex_2a.hex_a6.Thm_Formalism_HermitianLatticeCounting_Final_CuspThresholdCounts_deepChainV
import Theorems.hex_50.hex_1b.Thm_Formalism_HermitianLatticeCounting_Final_S7_deepBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (Cd : ℝ) (hCd : 1 ≤ Cd) : ∃ C₁₀ : ℝ, 1 ≤ C₁₀ ∧ ∀ (n q f : ℕ) (rd g b τ₁ τs ρ Kxx Bs D volG volK : ℝ),
    1 ≤ n → 1 ≤ q → q ^ 2 ≤ n → 1 ≤ f → 1 ≤ rd → 1 ≤ g → 2 ≤ b → 0 < τ₁ → τ₁ < τs →
    τs ≤ Ydat n f rd g b ^ (-(C₁₀ * (q : ℝ))) → 0 ≤ D → 0 < volK → 0 ≤ volG → 0 ≤ ρ →
    ρ ≤ Cd * (n : ℝ) ^ 2 * (f : ℝ) * g * rd * (2 * τ₁) ^ (1 / (q : ℝ)) →
    Kxx ≤ (Cd * ρ * (n : ℝ) ^ 2 * (f : ℝ) * b1 n q f b) ^ (2 * P0 n q f) * Bs →
    Bs ≤ D * volK⁻¹ * (Cd * (n : ℝ) ^ 2 * b1 n q f b) ^ (n ^ 2 * f) * (Cd / τ₁) ^ (4 * n ^ 2 * f) →
    volG / volK ≤ Ydat n f rd g b ^ (Cd * (n : ℝ) ^ 2 * (f : ℝ)) →
    volG * Kxx ≤ D * Real.exp (-((n : ℝ) ^ 2 * (f : ℝ))) := by
  obtain ⟨C', hC', hch⟩ := Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts.deepChainV Cd hCd
  obtain ⟨C₁₀, h1, hB⟩ := Formalism.HermitianLatticeCounting.Final.S7.deepBound C' hC'
  refine ⟨C₁₀, h1, fun n q f rd g b τ₁ τs ρ Kxx Bs D volG volK hn hq hq2 hf hrd hg hb hτ hlt hτs hD hvK hvG a b' c d
    hvol => ?_⟩
  have h2 := hch n q f rd g b τ₁ τs ρ Kxx Bs D volG volK hn hq hq2 hf hrd hg hb hτ hlt hD hvK hvG a b' c d hvol
  have h3 := hB n q f rd g b hn hq hq2 hf hrd hg hb
  have h4 : τs ^ (12 * n ^ 2 * f) ≤ (Ydat n f rd g b ^ (-(C₁₀ * (q : ℝ)))) ^ (12 * n ^ 2 * f) :=
    pow_le_pow_left₀ (le_trans hτ.le hlt.le) hτs _
  have hb1 : 0 ≤ b1 n q f b := by
    unfold Formalism.HermitianLatticeCounting.S7.b1
    positivity
  have hY0 : 0 ≤ Ydat n f rd g b := by
    unfold Formalism.HermitianLatticeCounting.S7.Ydat
    positivity
  have hYp : 0 ≤ Ydat n f rd g b ^ (C' * (n : ℝ) ^ 2 * (f : ℝ)) *
      (C' * (n : ℝ) ^ 4 * (f : ℝ) ^ 2 * g * rd * b1 n q f b) ^ (16 * q * n ^ 2 * f) := by
    have hC0 : 0 ≤ C' := by linarith
    exact mul_nonneg (Real.rpow_nonneg hY0 _) (pow_nonneg (by positivity) _)
  calc _ ≤ _ := h2
    _ = D * (Ydat n f rd g b ^ (C' * (n : ℝ) ^ 2 * (f : ℝ)) *
          (C' * (n : ℝ) ^ 4 * (f : ℝ) ^ 2 * g * rd * b1 n q f b) ^ (16 * q * n ^ 2 * f) * τs ^ (12 * n ^ 2 * f)) := by ring
    _ ≤ D * Real.exp (-((n : ℝ) ^ 2 * (f : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left h4 hYp) h3) hD
end Formalism.MainNotions.LeviCoordinates
