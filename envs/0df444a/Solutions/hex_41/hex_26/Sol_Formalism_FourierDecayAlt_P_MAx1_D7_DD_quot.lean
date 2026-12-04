-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.DD_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:47:55.725559+00:00
-- url     : https://prove2.me/submissions/c7de32ac-999e-4469-aed1-02291f632a8b

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_ed.hex_22.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_natDegree_sub_le_of_next
import Theorems.hex_5f.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pa_monic
import Theorems.hex_3a.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pa_natDegree
import Theorems.hex_cc.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pa_nextCoeff
import Theorems.hex_6f.hex_22.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_DD_dvd
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_31.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx7_DD_dvd
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_d1.hex_6f.Thm_Formalism_FourierDecayAlt_P_Mx7_natDegree_sub_le_of_next
import Theorems.hex_96.hex_dc.Thm_Formalism_FourierDecayAlt_P_Mx7_pa_monic
import Theorems.hex_ad.hex_60.Thm_Formalism_FourierDecayAlt_P_Mx7_pa_natDegree
import Theorems.hex_f0.hex_7f.Thm_Formalism_FourierDecayAlt_P_Mx7_pa_nextCoeff
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (s : Finset ℕ) (ρ : ℕ → ℂ) (hinj : ∀ i ∈ s, ∀ j ∈ s, ρ i = ρ j → i = j)
    (c : ℂ) (q1 : ℂ[X]) (N M : ℕ → ℂ)
    (H1 : ∀ l ∈ s, c * q1.eval (-ρ l) +
      M l * ((∏ j ∈ s.erase l, (-ρ l + ρ j)) * ∏ j ∈ s, (-ρ l + (ρ j + 1))) = 0)
    (H2 : ∀ l ∈ s, c * q1.eval (-(ρ l + 1)) -
      N l * ((∏ j ∈ s, (-(ρ l + 1) + ρ j)) * ∏ j ∈ s.erase l, (-(ρ l + 1) + (ρ j + 1))) = 0)
    (H3 : ∀ l ∈ s, ∀ m ∈ s, ρ m = ρ l + 1 →
      N l = 0 ∧ M m = 0 ∧ (X + C (ρ l + 1)) * (X + C (ρ l + 1)) ∣ q1)
    (hq1 : q1.Monic) (hdeg : q1.natDegree = 2 * s.card + 2) (e : ℂ)
    (he : e = q1.nextCoeff - ∑ i ∈ s, ρ i - ∑ i ∈ s, (ρ i + 1)) :
    ∃ r : ℂ, DD s ρ c q1 N M = pa s ρ * pa s (fun i => ρ i + 1) *
      (C c * ((X + C 0) * (X + C e)) + C r) := by
  have hdv := DD_dvd s ρ hinj c q1 N M H1 H2 H3
  generalize hX12 : pa s ρ * pa s (fun i => ρ i + 1) = coord_mul_inv_coord_eq_one at hdv ⊢
  have hXm : coord_mul_inv_coord_eq_one.Monic := by rw [← hX12]; exact (pa_monic _ _).mul (pa_monic _ _)
  have hXd : coord_mul_inv_coord_eq_one.natDegree = 2 * s.card := by
    rw [← hX12, Monic.natDegree_mul (pa_monic _ _) (pa_monic _ _), pa_natDegree, pa_natDegree]; ring
  have hXn : coord_mul_inv_coord_eq_one.nextCoeff = ∑ i ∈ s, ρ i + ∑ i ∈ s, (ρ i + 1) := by
    rw [← hX12, Monic.nextCoeff_mul (pa_monic _ _) (pa_monic _ _), pa_nextCoeff, pa_nextCoeff]
  generalize hg : ((X + C 0) * (X + C e) : ℂ[X]) = g
  have hgm : g.Monic := by rw [← hg]; exact (monic_X_add_C _).mul (monic_X_add_C _)
  have hgd : g.natDegree = 2 := by
    rw [← hg, Monic.natDegree_mul (monic_X_add_C _) (monic_X_add_C _), natDegree_X_add_C, natDegree_X_add_C]
  have hgn : g.nextCoeff = e := by
    rw [← hg, Monic.nextCoeff_mul (monic_X_add_C _) (monic_X_add_C _), nextCoeff_X_add_C, nextCoeff_X_add_C]; ring
  have h1 : (q1 - coord_mul_inv_coord_eq_one * g).natDegree ≤ 2 * s.card := by
    apply natDegree_sub_le_of_next _ _ _ hq1 (hXm.mul hgm) hdeg
    · rw [Monic.natDegree_mul hXm hgm, hXd, hgd]
    · rw [Monic.nextCoeff_mul hXm hgm, hXn, hgn, he]; ring
  have hR : (DD s ρ c q1 N M - C c * (coord_mul_inv_coord_eq_one * g)).natDegree ≤ 2 * s.card := by
    have : DD s ρ c q1 N M - C c * (coord_mul_inv_coord_eq_one * g) = C c * (q1 - coord_mul_inv_coord_eq_one * g) +
        ((∑ l ∈ s, C (M l) * (pa (s.erase l) ρ * pa s (fun i => ρ i + 1))) -
          (∑ l ∈ s, C (N l) * (pa s ρ * pa (s.erase l) (fun i => ρ i + 1)))) := by
      unfold DD; ring
    rw [this]
    refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1) ((natDegree_sub_le_of_le ?_ ?_).trans (le_of_eq (max_self _)))
    · apply natDegree_sum_le_of_forall_le
      intro l hl
      refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      rw [pa_natDegree, pa_natDegree, Finset.card_erase_of_mem hl]; omega
    · apply natDegree_sum_le_of_forall_le
      intro l hl
      refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      rw [pa_natDegree, pa_natDegree, Finset.card_erase_of_mem hl]; omega
  obtain ⟨S, hS⟩ : coord_mul_inv_coord_eq_one ∣ DD s ρ c q1 N M - C c * (coord_mul_inv_coord_eq_one * g) :=
    dvd_sub hdv (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
  have hS0 : S.natDegree = 0 := by
    by_cases h0 : S = 0
    · rw [h0]; simp
    · rw [hS, Monic.natDegree_mul' hXm h0, hXd] at hR; omega
  refine ⟨S.coeff 0, ?_⟩
  rw [← eq_C_of_natDegree_eq_zero hS0]
  linear_combination hS
end Formalism.FourierDecayAlt.P.MAx1.D7
