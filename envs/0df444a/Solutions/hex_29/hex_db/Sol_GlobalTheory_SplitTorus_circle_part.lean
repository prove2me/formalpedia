-- Prove2me | solution 1 for GlobalTheory.SplitTorus.circle_part
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:55.732405+00:00
-- url     : https://prove2.me/submissions/5d0c8dbb-54ef-498d-bd63-a496974b1036

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_IwDelta_detOn_eq_one
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_SplitTorus_central
import Theorems.hex_42.hex_91.Thm_GlobalTheory_SplitTorus_comm_J
import Theorems.hex_94.hex_35.Thm_GlobalTheory_SplitTorus_jm_mul_self
import Theorems.hex_d6.hex_a8.Thm_GlobalTheory_SplitTorus_keep
import Theorems.hex_24.hex_c3.Thm_GlobalTheory_SplitTorus_lie_algebra_split_torus_generator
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
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0) (θ : ℝ) :
    expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ ∈ KG ε ⊓ leviOne ε W ∧
      ∀ m ∈ leviOne ε W, expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ * m =
        m * expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ := by
  have hT := lie_algebra_split_torus_generator hP hpq hG
  have hg : uMat (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ) =
      P * diagonal (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a))
        * P⁻¹ := toM_expG_conj hP _ hT θ
  have hgJ := (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ).2
  change (uMat _)ᴴ * Jm ε * uMat _ = Jm ε at hgJ
  have hdp : (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a)) p =
      Complex.exp (θ * Complex.I) := by simp [Pi.single_apply, hpq]
  have hdq : (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a)) q =
      Complex.exp (θ * Complex.I) := by simp [Pi.single_apply, hpq.symm]
  have hd : ∀ a, a ≠ p → a ≠ q →
      (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a)) a = 1 := by
    intro a hap haq; simp [Pi.single_apply, hap, haq]
  have hd' : ∀ a, a ≠ p → a ≠ q →
      (fun a => Complex.exp (-(θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a))) a = 1 := by
    intro a hap haq; simp [Pi.single_apply, hap, haq]
  have hdd : ∀ a, (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a)) a *
      (fun a => Complex.exp (-(θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a))) a = 1 := by
    intro a; simp only; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcomm := comm_J hP hpq hG hc _ _ hdp hdq hd
  rw [← hg] at hcomm
  have hunit : (uMat (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ))ᴴ *
      uMat (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ) = 1 := by
    set M := uMat (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ)
    calc Mᴴ * M = Mᴴ * (Jm ε * Jm ε) * M := by rw [jm_mul_self, Matrix.mul_one]
      _ = Mᴴ * Jm ε * (Jm ε * M) := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * Jm ε * M * Jm ε := by rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hgJ, jm_mul_self]
  have hflag := mem_flagM' hW h he _ (fun y hy => keep hP hpq hG hc _ _ hd hd' hdd _ hg hgJ y hy)
  refine ⟨Subgroup.mem_inf.2 ⟨?_, ?_⟩, fun m hm => central hP hpq hG h hW hj he hc _ _ hdp hdq hd _ hg m hm⟩
  · show toM _ ∈ Kset ε
    exact ⟨Matrix.mem_unitaryGroup_iff'.2 (by rw [star_eq_conjTranspose]; exact hunit), hcomm⟩
  · exact ⟨hflag, fun i => GlobalTheory.IwDelta.detOn_eq_one ⟨hunit, hflag⟩ i⟩
