-- Prove2me | solution 1 for GlobalTheory.Chamber.sum_eps_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:57:13.050462+00:00
-- url     : https://prove2.me/submissions/6dc3a5fa-b94c-4313-ab55-b26dd086ba54

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZeroStatement
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependentStatement
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZeroStatement
import Definitions.hex_b6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonSumLeviZero
import Theorems.hex_59.hex_a9.Thm_GlobalTheory_Chamber_ConstEps_finrank_aP
import Theorems.hex_79.hex_6f.Thm_GlobalTheory_Chamber_ConstEps_exists_ext
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Chamber_ConstEps_epsOf_smul
import Theorems.hex_12.hex_5f.Thm_GlobalTheory_Chamber_ConstEps_smul_mem_generic
import Theorems.hex_98.hex_66.Thm_GlobalTheory_Chamber_mem_parP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber Filter Topology
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory.Chamber.ConstEps
namespace GlobalTheory.Chamber
theorem _root_.solution : ∀ (k : ℕ) (𝔞 : Submodule ℝ (A0 k)) (S : Finset (SV k)), IsLevi 𝔞 →
    S ∈ parF 𝔞 ∅ → aP S ≠ 𝔞 → ∀ l ∈ generic k, ∑ P ∈ parP 𝔞 S, eps P S l = 0 := by
  intro k 𝔞 S _ hS hne l hl
  obtain ⟨F, hF, hE⟩ := exists_ext 𝔞 S hS
  obtain ⟨hS1, hS2, -⟩ := mem_parF.1 hS
  set d := Module.finrank ℝ 𝔞 - S.card with hd
  have hd0 : d ≠ 0 := by
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hS2 hne)
    rw [finrank_aP hS1] at this
    omega
  have hcard : ∀ P ∈ parP 𝔞 S, (P \ S).card = d := fun P hP => by
    obtain ⟨h1, h2, h3⟩ := mem_parP.1 hP
    rw [card_sdiff_of_subset h3, ← finrank_aP h1, h2]
  have key : ∀ t : ℝ, t ≠ 0 → (t : ℂ) ^ d * F (t • l) = ∑ P ∈ parP 𝔞 S, eps P S l := fun t ht => by
    rw [hE _ (smul_mem_generic hl ht), mul_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [← hcard P hP]
    exact epsOf_smul _ _ l ht
  have hc : Continuous fun t : ℝ => (t : ℂ) ^ d * F (t • l) := by fun_prop
  have h1 : Tendsto (fun t : ℝ => (t : ℂ) ^ d * F (t • l)) (𝓝[≠] 0) (𝓝 0) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [hd0] using this
  have h2 : Tendsto (fun t : ℝ => (t : ℂ) ^ d * F (t • l)) (𝓝[≠] 0) (𝓝 (∑ P ∈ parP 𝔞 S, eps P S l)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (key t ht).symm)
  exact tendsto_nhds_unique h2 h1
end GlobalTheory.Chamber
