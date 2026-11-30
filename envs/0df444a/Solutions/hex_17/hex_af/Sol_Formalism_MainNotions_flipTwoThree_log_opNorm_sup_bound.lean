-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.log_opNorm_sup_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:47:10.037194+00:00
-- url     : https://prove2.me/submissions/9bc0c544-1a59-4cae-a4dc-96a0d8e65ce9

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_8f.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_numbers_of_nums
import Theorems.hex_74.hex_17.Thm_Formalism_MainNotions_flipTwoThree_nums_logs
import Theorems.hex_d7.hex_c9.Thm_Formalism_MainNotions_flipTwoThree_ranks_facts
import Theorems.hex_42.hex_bf.Thm_Formalism_MainNotions_flipTwoThree_n_size
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_80.hex_ea.Thm_Formalism_HermitianLattices_TraceIntegrality_first_zeta_arithmetic_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (Cn : ℝ) : ∃ C : ℝ, ∀ (D : D7) (u : D.what₂.Word) (x b L b' Sc eta : ℝ),
    Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta → Wts D u Cn x b b' Sc eta →
    ∀ i < D.R.m, ∀ (s : D.what₂.LL →+* ℂ) (n : D.what₂.Tau → ℕ), (∀ τ, (n τ : ℝ) = (absQ (nuLift D u τ i) : ℝ)) →
      lBl D u i s n + (logSupBoundLevelFree D u i s + lJ D i n) ≤ lBl D u i s n + Real.log (thetaLocalFactorAtIndex D u i s ^ 2) +
        C * D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N (i + 1) : ℝ) ^ 2 *
          (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) := by
  obtain ⟨C, hC⟩ := Formalism.HermitianLattices.TraceIntegrality.first_zeta_arithmetic_bound (max Cn 0 + 4) (by positivity)
  refine ⟨C, fun D u x b L b' Sc eta hN hW i hi s n hnR => ?_⟩
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  rw [max_eq_left hCn] at hC
  obtain ⟨hlogn, hlv, hlxb, h8, -, -⟩ := nums_logs hN
  have hx2 : 2 ≤ x := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNum := numbers_of_nums 1 le_rfl (by linarith) hN
  obtain ⟨hN1, hN'1, hNN', hN'm, hm1, hf1, hfN, -⟩ := ranks_facts D i hi
  have hN'R : (1 : ℝ) ≤ (D.R.N (i + 1) : ℝ) := by exact_mod_cast hN'1
  have hfR : (1 : ℝ) ≤ (D.R.f : ℝ) := by exact_mod_cast hf1
  have hlT0 := hNum.logT_nonneg
  have hlg0 := hNum.logg_nonneg
  have key := hC D.what₂.Tau (D.R.N i) (D.R.N (i + 1)) D.R.m n (fun τ => Real.log (hook (nuLift D u τ i)))
    (fun τ => Real.log (D.gx.Om τ s)) D.host.v L (Real.log (Tu D u)) (Real.log ((D.host.g 0 : ℝ) * D.host.g 1))
    (lBl D u i s n + (logSupBoundLevelFree D u i s + lJ D i n)) 0 0 0 (lBl D u i s n + (logSupBoundLevelFree D u i s + lJ D i n))
    (logSupBoundLevelFree D u i s + lJ D i n) (logSupBoundLevelFree D u i s) (Real.log (thetaLocalFactorAtIndex D u i s ^ 2))
  rw [D.what₂.card_Tau] at key
  have hlfN : 0 ≤ Real.log ((D.R.f : ℝ) * D.R.N (i + 1)) := Real.log_nonneg (by nlinarith)
  exact key hf1 hN1 hNN' hm1 hNum.one_le_v hL1 hlT0 hlg0 (hlogn _ hf1 hfN) (hlogn _ hN'1 hN'm) hlv
    (n_size hN hW i hi n hnR) (by linarith) (by positivity) (by positivity) (by positivity) le_rfl le_rfl le_rfl
end Formalism.MainNotions.flipTwoThree
