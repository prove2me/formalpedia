-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.pres_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:06:47.932571+00:00
-- url     : https://prove2.me/submissions/22271857-4848-4afd-b94a-2a260269c18c

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_80.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdealStatement
import Definitions.hex_31.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatOfSimpleLoweringNilpotentStatement
import Definitions.hex_a4.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirEqOfSingularWeightVectorStatement
import Definitions.hex_b9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfLowExponentCasimirStatement
import Definitions.hex_20.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVermaStatement
import Definitions.hex_83.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpanStatement
import Definitions.hex_05.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorSpannedByWeightVectorsStatement
import Definitions.hex_a3.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpan
import Theorems.hex_e9.hex_a4.Thm_GlobalTheory_CompanionTheory_PresRho_mem_Jp_of_adW
import Theorems.hex_50.hex_69.Thm_GlobalTheory_CompanionTheory_PresRho_word_mem_lowSpan
import Theorems.hex_0d.hex_11.Thm_GlobalTheory_CompanionTheory_PresRho_rho_cast
import Theorems.hex_ca.hex_3a.Thm_GlobalTheory_CompanionTheory_PresRho_act_eq_zero_of_sqSpan
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b9.hex_a1.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_word_mem_lowSpan
import Theorems.hex_67.hex_40.Thm_GlobalTheory_CompanionTheory_PresRho_act_word
import Theorems.hex_1c.hex_0b.Thm_GlobalTheory_CompanionTheory_PresRho_exists_act
import Theorems.hex_1c.hex_d8.Thm_GlobalTheory_T_annihilator_spanned_by_weight_vectors
import Theorems.hex_26.hex_79.Thm_GlobalTheory_T_low_span_inf_ideal_le_square_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho
theorem _root_.solution : ∀ {n : ℕ} {A Z : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup Z] [Module ℂ Z]
    (G : Fin n → Fin n → Module.End ℂ A) (F : Fin n → Fin n → Module.End ℂ Z),
    Formalism.REAL.GlRel G → Formalism.REAL.GlRel F → ∀ t : A, t ≠ 0 →
    (∀ a, G a a t = ((rhoV n a : ℝ) : ℂ) • t) → (∀ a b, a < b → G a b t = 0) →
    ∀ z : Z, (∀ i j : Fin n, (j : ℕ) = i + 1 → ((F j i) ^ 2) z = 0) →
    ∀ (s : Finset (List (Fin n × Fin n))) (coef : List (Fin n × Fin n) → ℂ), (∀ l ∈ s, ∀ p ∈ l, p.2 < p.1) →
    ∑ l ∈ s, coef l • (l.map fun p => G p.1 p.2).prod t = 0 →
    ∑ l ∈ s, coef l • (l.map fun p => F p.1 p.2).prod z = 0 := by
  intro n A Z _ _ _ _ G F hG hF t ht0 hd hu z hz s coef hs hsum
  obtain ⟨φ, hφ⟩ := exists_act G hG
  obtain ⟨ψ, hψ⟩ := exists_act F hF
  have hd' : ∀ k, φ (e (k, k)) t = rhoVec n k • t := fun k => by
    rw [hφ, hd, rho_cast]
  have hu' : ∀ a : Fin n × Fin n, IsUpper a → φ (e a) t = 0 := fun a ha => by
    rw [show e a = e (a.1, a.2) from rfl, hφ]; exact hu _ _ ha
  set Y : U n := ∑ l ∈ s, coef l • word l with hY
  have hYlow : Y ∈ lowSpan n :=
    Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (word_mem_lowSpan (hs l hl))
  have hYt : φ Y t = 0 := by
    rw [hY, map_sum, LinearMap.sum_apply, ← hsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, LinearMap.smul_apply, act_word φ hφ]
  have hYJ : Y ∈ Jp n := by
    refine (Submodule.span_le.2 ?_) (GlobalTheory.T.annihilator_spanned_by_weight_vectors φ t hd' Y hYt)
    rintro y ⟨μ, hy, h0⟩
    exact mem_Jp_of_adW φ t ht0 hd' hu' (-ht μ + 1).toNat μ y (by omega) hy h0
  have hYs := GlobalTheory.T.low_span_inf_ideal_le_square_span Y hYlow hYJ
  have h := act_eq_zero_of_sqSpan ψ hψ z hz hYs
  rw [hY, map_sum, LinearMap.sum_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, LinearMap.smul_apply, act_word ψ hψ]
end GlobalTheory.CompanionTheory.PresRho
