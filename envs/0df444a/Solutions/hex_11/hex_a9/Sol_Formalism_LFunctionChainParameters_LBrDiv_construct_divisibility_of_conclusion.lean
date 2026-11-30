-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBrDiv.construct_divisibility_of_conclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:05:14.72986+00:00
-- url     : https://prove2.me/submissions/77c045b8-389a-48fa-a84f-a395da0dfcd1

import Definitions.hex_6d.hex_b0.Def_Formalism_SizeWindowBrackets_SBrDiv
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
import Theorems.hex_aa.hex_28.Thm_Formalism_LFunctionChainParameters_LBrDiv_construct_parameter_definitions
import Theorems.hex_41.hex_4e.Thm_Formalism_LFunctionChainParameters_LBrDiv_mu_constant_of_blocks
import Theorems.hex_c3.hex_db.Thm_Formalism_LFunctionChainParameters_LBrDiv_function_of_places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBrDiv
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain2
namespace Formalism.LFunctionChainParameters.LBrDiv
theorem _root_.solution : MkDivOfConcl := by
  intro H _ _ _ W _ m G C D ell N TT T2 a w Fm logOm C0 Dd XE R ψ hD hXE hX' hR hψ hC hx hk hLa h u0 u
  have h1 := h u0 u
  unfold ThmConcl at h1
  rw [Finset.sum_map, Finset.card_map] at h1
  have hmu := (mu_constant_of_blocks (W u0) m (Fm u0) (Dd u0) (hD u0) (XE u0) (hXE u0) (hX' u0) (R u0) (hR u0)
    (ψ u0) (hψ u0)).1
  have hFo := function_of_places (W u0) m (Fm u0)
  rw [← hmu, ← hFo] at h1
  have hNc : 0 ≤ (mkData G C.cHH D ell N TT T2 a w Fm).Nc :=
    (construct_parameter_definitions H W m G C.cHH D ell N TT T2 a w Fm).2.2.2.2.2.1 hx hk
  set Nc := (mkData G C.cHH D ell N TT T2 a w Fm).Nc with hNcdef
  show muDef (Fm u0).b' (Fm u0).X' (Fm u0).cc + (Fm u0).h u - (Fm u0).Fo ≤
    (∑ t : TT, ((m : ℝ) * (ph (a t) - a t * logOm) - a t * Real.log ((Fm u0).T u : ℝ)))
      + C.cDiv * (Fintype.card TT : ℝ) * (G.x * Real.exp (G.x ^ G.ε)) * G.La
      + C.cDiv * (m : ℝ) * ((2 * (Fintype.card H : ℝ)) * m * Real.exp (G.x ^ G.ε) * G.x ^ G.ε + Nc)
        * G.x ^ (C.eDiv * G.ε)
  rw [Finset.sum_coe_sort TT
    (fun t => (m : ℝ) * (ph (a t) - a t * logOm) - a t * Real.log ((Fm u0).T u : ℝ)), Fintype.card_coe]
  have hsum : (∑ t ∈ TT, ((m : ℝ) * (Formalism.LatticeIndexTer.ph ((fun ρ : E0 × H => a ρ.2) (topEmb H t))
        - (fun ρ : E0 × H => a ρ.2) (topEmb H t) * logOm)
        - (fun ρ : E0 × H => a ρ.2) (topEmb H t) * Real.log ((Fm u0).T u : ℝ)))
      = ∑ t ∈ TT, ((m : ℝ) * (ph (a t) - a t * logOm) - a t * Real.log ((Fm u0).T u : ℝ)) := rfl
  rw [hsum] at h1
  have he : 0 ≤ Real.exp (G.x ^ G.ε) := (Real.exp_pos _).le
  have hX : 0 ≤ (TT.card : ℝ) * (G.x * Real.exp (G.x ^ G.ε)) * G.La :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hx he)) hLa
  have hB : 0 ≤ (2 * (Fintype.card H : ℝ)) * m * Real.exp (G.x ^ G.ε) * G.x ^ G.ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) he)
      (Real.rpow_nonneg hx _)
  have hY : 0 ≤ (m : ℝ) * ((2 * (Fintype.card H : ℝ)) * m * Real.exp (G.x ^ G.ε) * G.x ^ G.ε + Nc)
      * G.x ^ (C.eDiv * G.ε) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hB hNc)) (Real.rpow_nonneg hx _)
  have h2 := mul_le_mul_of_nonneg_right hC (add_nonneg hX hY)
  nlinarith [h1, h2]
end Formalism.LFunctionChainParameters.LBrDiv
