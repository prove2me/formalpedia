-- Prove2me | solution 1 for Formalism.L2.Th1.D.ChainWitness.fieldWitness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:51:35.806739+00:00
-- url     : https://prove2.me/submissions/ef61a5fb-c362-44b7-9d27-a2608bb47f1d

import Definitions.hex_aa.hex_ab.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementN
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_79.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NonVac
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_e5.hex_eb.Thm_Formalism_InvariantFactorPaths_G7_Top_gcIsBeta
import Theorems.hex_ce.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_Top_gcUnique
import Theorems.hex_56.hex_74.Thm_Formalism_InvariantFactorPaths_G7_Top_lawExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D Formalism.L2.Th1.D.ChainWitness
open Formalism.L2.Th1.D
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.DworkPowerSeriesWeights (Integral Unram)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog Simeq Gser BetaHyp)
namespace Formalism.L2.Th1.D.ChainWitness
theorem _root_.solution (hF : KurFrob) (hR : KurRoots) (hC : KurComplete) (hT : TrDualExists)
    (hB : FOfBetaHyp) (l : ℕ) [Fact l.Prime] (hl : 2 < l) (ν : ℕ) [NeZero ν] :
    ∃ σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l, UnrOK (MaximalUnramifiedExtension l) l σ ∧ CompleteSpace (MaximalUnramifiedExtension l) ∧
      (∀ a, ‖(MaximalUnramifiedExtension l).subtype a‖ = ‖a‖) ∧
      (∃ ζ : MaximalUnramifiedExtension l, IsPrimitiveRoot ζ (l ^ 2 - 1)) ∧
      (∃ ζ : MaximalUnramifiedExtension l, IsPrimitiveRoot ζ (l ^ (2 * ν) - 1)) ∧
      2 ≤ 2 * ν ∧ Even (2 * ν) ∧
      (∃ ϖ : ℂ_[l], ϖ ^ (l ^ 2 - 1) = (l : ℂ_[l])) ∧
      (∃ om oms : Fin ν → MaximalUnramifiedExtension l, OwOK (2 * ν) σ om oms ∧ TrDual (2 * ν) σ om oms) ∧
      ∃ F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l), IsLawOfLog l F ∧
        ∃ be : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l), F1 F be ∧ F2 l σ be ∧ ¬ Simeq be 0 := by
  obtain ⟨σ, hσ, -⟩ := hF l hl
  have hl1 : 1 < l := by omega
  have hnd : ∀ k : ℕ, 0 < k → 0 < l ^ k - 1 ∧ ¬ l ∣ l ^ k - 1 := by
    intro k hk
    have h1 : 1 < l ^ k := Nat.one_lt_pow hk.ne' hl1
    refine ⟨by omega, fun hdv => ?_⟩
    have h2 : l ∣ l ^ k := dvd_pow_self l hk.ne'
    have h3 : l ∣ 1 := by
      have := (Nat.dvd_sub h2 hdv)
      rwa [Nat.sub_sub_self h1.le] at this
    exact absurd (Nat.le_of_dvd one_pos h3) (by omega)
  have hν : 0 < ν := Nat.pos_of_ne_zero (NeZero.ne ν)
  obtain ⟨ζ2, hζ2⟩ := hR l (l ^ 2 - 1) (hnd 2 (by norm_num)).1 (hnd 2 (by norm_num)).2
  obtain ⟨ζd, hζd⟩ := hR l (l ^ (2 * ν) - 1) (hnd _ (by omega)).1 (hnd _ (by omega)).2
  have hdual := hT (MaximalUnramifiedExtension l) l (2 * ν) σ hσ (even_two_mul ν) ζd hζd
  rw [Nat.mul_div_cancel_left ν two_pos] at hdual
  obtain ⟨F, hFl⟩ := (Formalism.InvariantFactorPaths.G7.Top.lawExists (MaximalUnramifiedExtension l) l hσ.1 hσ.2.2.1).1
  have h1 : σ (σ (1 : MaximalUnramifiedExtension l)) = 1 := by simp
  have hbeta := Formalism.InvariantFactorPaths.G7.Top.gcIsBeta (MaximalUnramifiedExtension l) l σ hσ F hFl 1 (by simp) h1
  have hFF := hB (MaximalUnramifiedExtension l) l σ hσ ⟨ζ2, hζ2⟩ F hFl _ hbeta
  refine ⟨σ, hσ, hC l, fun _ => rfl, ⟨ζ2, hζ2⟩, ⟨ζd, hζd⟩, by omega, even_two_mul ν, ?_, hdual,
    F, hFl, _, hFF.1, hFF.2, ?_⟩
  · exact IsAlgClosed.exists_pow_nat_eq _ (hnd 2 (by norm_num)).1
  · intro h0
    have hz : (Gser l (0 : MaximalUnramifiedExtension l) (σ 0)) = 0 := by simp [Gser]
    have := Formalism.InvariantFactorPaths.G7.Top.gcUnique (MaximalUnramifiedExtension l) l σ hσ 1 0 h1 (by simp) (by rw [hz]; exact h0)
    exact one_ne_zero this
end Formalism.L2.Th1.D.ChainWitness
