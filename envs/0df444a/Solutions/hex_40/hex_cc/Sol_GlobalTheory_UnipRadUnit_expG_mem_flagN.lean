-- Prove2me | solution 1 for GlobalTheory.UnipRadUnit.expG_mem_flagN
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:00:31.621931+00:00
-- url     : https://prove2.me/submissions/35ee2bee-2a0c-40d8-8f9b-84ed71a594d8

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpace
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Theorems.hex_0a.hex_c7.Thm_GlobalTheory_UnipRadUnit_RadCond_exp_mulVec
import Theorems.hex_1f.hex_3e.Thm_GlobalTheory_UnipRadUnit_RadCond_smul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.UnipRadUnit
variable {n : ℕ}
theorem solution {ε : Fin n → Bool} {a : ℕ} {j : Fin a → ℕ}
    {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)} (h : 0 < a) (hW : IsIsoFlag ε j W) (hj : j ⟨0, h⟩ = 1)
    {e : Fin n → ℂ} (he : e ∈ W ⟨1, Nat.succ_lt_succ h⟩) (he0 : e ≠ 0)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ lieSet ε) (hR : RadCond ε e Y) (t : ℝ) :
    expG ε Y t ∈ flagN ε W := by
  obtain ⟨hW0, hmono, hrank, hiso⟩ := hW
  have hrank1 : Module.finrank ℂ (W ⟨1, Nat.succ_lt_succ h⟩) = 1 := by
    have h1 := hrank ⟨0, h⟩
    have hc : (⟨0, h⟩ : Fin a).castSucc = 0 := Fin.ext rfl
    rw [hc, hW0, finrank_bot, hj, zero_add] at h1
    exact h1
  have hspan : ∀ y ∈ W ⟨1, Nat.succ_lt_succ h⟩, ∃ d : ℂ, y = d • e := by
    intro y hy
    have he0' : (⟨e, he⟩ : W ⟨1, Nat.succ_lt_succ h⟩) ≠ 0 := fun h0 => he0 (congrArg Subtype.val h0)
    obtain ⟨d, hd⟩ := (finrank_eq_one_iff_of_nonzero' _ he0').mp hrank1 ⟨y, hy⟩
    exact ⟨d, (congrArg Subtype.val hd).symm⟩
  have hlast : W ⟨1, Nat.succ_lt_succ h⟩ ≤ W (Fin.last a) := hmono (Fin.le_last _)
  have hperp : ∀ y ∈ W (Fin.last a), star e ⬝ᵥ (Jm ε *ᵥ y) = 0 := fun y hy => hiso e (hlast he) y hy
  have hRZ := hR.smul (t : ℂ)
  have hexp : uMat (expG ε Y t) = NormedSpace.exp ((t : ℂ) • Y) := toM_expG ε Y t hY
  have key : ∀ y, star e ⬝ᵥ (Jm ε *ᵥ y) = 0 → ∃ c : ℂ, uMat (expG ε Y t) *ᵥ y - y = c • e := by
    intro y hy
    rw [hexp, hRZ.exp_mulVec y hy, add_sub_cancel_left]
    exact hRZ.2.1 y hy
  refine ⟨fun i y hy => ?_, fun y hy => ?_⟩
  · have hy' := hperp y (hmono (Fin.le_last _) hy)
    rcases Nat.eq_zero_or_pos i.val with hi | hi
    · have hi' : i.succ = ⟨1, Nat.succ_lt_succ h⟩ := Fin.ext (by simp [hi])
      rw [hi'] at hy
      obtain ⟨d, rfl⟩ := hspan y hy
      rw [hexp, hRZ.exp_mulVec _ hy', add_sub_cancel_left, mulVec_smul, hRZ.1, smul_zero]
      exact zero_mem _
    · obtain ⟨c, hc⟩ := key y hy'
      rw [hc]
      have hle : (⟨1, Nat.succ_lt_succ h⟩ : Fin (a + 1)) ≤ i.castSucc := by
        rw [Fin.le_def]; simp; omega
      exact hmono hle (Submodule.smul_mem _ c he)
  · obtain ⟨c, hc⟩ := key y (hy e (hlast he))
    rw [hc]
    exact hlast (Submodule.smul_mem _ c he)
