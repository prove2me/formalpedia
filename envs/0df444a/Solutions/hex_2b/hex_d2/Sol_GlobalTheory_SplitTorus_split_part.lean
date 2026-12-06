-- Prove2me | solution 1 for GlobalTheory.SplitTorus.split_part
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:24:51.239561+00:00
-- url     : https://prove2.me/submissions/6ae8f7fb-2125-4953-b89a-3af65af478ab

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_0d.hex_7b.Thm_GlobalTheory_SplitTorus_act_col
import Theorems.hex_2e.hex_b4.Thm_GlobalTheory_SplitTorus_col_ne_zero
import Theorems.hex_b2.hex_cb.Thm_GlobalTheory_SplitTorus_first_flag_space_one_dimensional
import Theorems.hex_d6.hex_a8.Thm_GlobalTheory_SplitTorus_keep
import Theorems.hex_be.hex_e5.Thm_GlobalTheory_SplitTorus_lie_H
import Theorems.hex_49.hex_8e.Thm_GlobalTheory_SplitTorus_toM_expG_conj
import Theorems.hex_64.hex_bb.Thm_P2M_GlobalTheory_SplitTorus_mem_flagM__2327f5787457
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
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution {a : ℕ} {j : Fin a → ℕ} {W : Flag n a} (h : 0 < a) (hW : IsIsoFlag ε j W)
    (hj : j ⟨0, h⟩ = 1) {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (he : P *ᵥ Pi.single p 1 ∈ W ⟨1, Nat.succ_lt_succ h⟩) {c : ℂ}
    (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0) (x : ℝ) :
    IsSplit ε W (Pi.single ⟨0, h⟩ x) (expG ε (P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹) x) := by
  have hH := lie_H hP hpq hG
  have hg : uMat (expG ε (P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹) x) =
      P * diagonal (fun a => Complex.exp (x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a)) * P⁻¹ :=
    toM_expG_conj hP _ hH x
  have hgJ := (expG ε (P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹) x).2
  change (uMat _)ᴴ * Jm ε * uMat _ = Jm ε at hgJ
  have hd : ∀ a, a ≠ p → a ≠ q →
      (fun a => Complex.exp (x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a)) a = 1 := by
    intro a hap haq; simp [Pi.single_apply, hap, haq]
  have hd' : ∀ a, a ≠ p → a ≠ q →
      (fun a => Complex.exp (-(x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a))) a = 1 := by
    intro a hap haq; simp [Pi.single_apply, hap, haq]
  have hdd : ∀ a, (fun a => Complex.exp (x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a)) a *
      (fun a => Complex.exp (-(x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a))) a = 1 := by
    intro a; simp only; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hk := fun y hy => keep hP hpq hG hc _ _ hd hd' hdd _ hg hgJ y hy
  have hel : P *ᵥ Pi.single p 1 ∈ W (Fin.last a) := hW.2.1 (Fin.le_last _) he
  refine ⟨mem_flagM' hW h he _ hk, ?_, ?_⟩
  · intro i y hy
    by_cases hi : i = ⟨0, h⟩
    · subst hi
      obtain ⟨t, rfl⟩ := first_flag_space_one_dimensional hW h hj he (col_ne_zero hP p) hy
      rw [Pi.single_eq_same, mulVec_smul, hg, act_col hP]
      have h1 : Complex.exp (x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) p) =
          ((Real.exp x : ℝ) : ℂ) := by simp [Pi.single_apply, hpq, Complex.ofReal_exp]
      rw [h1, smul_comm, sub_self]
      exact zero_mem _
    · rw [Pi.single_eq_of_ne hi, Real.exp_zero, Complex.ofReal_one, one_smul]
      have hb : bJ ε (P *ᵥ Pi.single p 1) y = 0 :=
        hW.2.2.2 _ hel y (hW.2.1 (Fin.le_last _) hy)
      obtain ⟨s, hs⟩ := (hk y hb).1
      rw [hs, add_sub_cancel_left]
      have hle : (⟨1, Nat.succ_lt_succ h⟩ : Fin (a + 1)) ≤ i.castSucc :=
        Fin.le_def.2 (by rw [Fin.coe_castSucc]; exact Nat.one_le_iff_ne_zero.2 (fun h0 => hi (Fin.ext h0)))
      exact Submodule.smul_mem _ s (hW.2.1 hle he)
  · intro y hy
    obtain ⟨s, hs⟩ := (hk y (hy _ hel)).1
    rw [hs, add_sub_cancel_left]
    exact Submodule.smul_mem _ s hel
