-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.word_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:25:01.723928+00:00
-- url     : https://prove2.me/submissions/be2efe28-06ea-4b56-99c2-edf0d098b70b

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_2f.hex_86.Thm_GlobalTheory_ThetaAllChar_dHeisWord_add
import Theorems.hex_d8.hex_21.Thm_GlobalTheory_ThetaAllChar_dHeisWord_concat
import Theorems.hex_17.hex_bd.Thm_GlobalTheory_ThetaAllChar_dHeis_one_mul
import Theorems.hex_fc.hex_6c.Thm_GlobalTheory_ThetaAllChar_exists_bound
import Theorems.hex_13.hex_ed.Thm_GlobalTheory_ThetaAllChar_hasDerivAt_and_isTheta
import Theorems.hex_0f.hex_8e.Thm_GlobalTheory_ThetaAllChar_isExpChar_one
import Theorems.hex_86.hex_9a.Thm_GlobalTheory_ThetaAllChar_isTheta_one_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsExpChar ψ) (Ls : List (ℝ →+ WO S T)) (hL : ∀ L ∈ Ls, IsRealDir L) :
    ∀ g, IsThetaFunO ψ S T g → ∃ (Ms : List (List (ℝ →+ WO S T))) (C : ℝ), 0 ≤ C ∧ (∀ M ∈ Ms, ∀ L ∈ M, IsRealDir L) ∧
      ∀ Φ, IsThetaFunO 1 S T Φ → ∀ B : ℝ, 0 ≤ B → (∀ M ∈ Ms, ∀ w, ‖dHeisWord 1 S T M Φ w‖ ≤ B) →
        ∀ w, ‖dHeisWord ψ S T Ls (Φ * g) w‖ ≤ C * B := by
  induction Ls using List.reverseRecOn with
  | nil =>
    intro g hg
    obtain ⟨Bg, hBg0, hBg⟩ := exists_bound hψ.2.1 hg
    refine ⟨[[]], Bg, hBg0, by simp, ?_⟩
    intro Φ _ B hB hΦB w
    have h1 : ‖Φ w‖ ≤ B := hΦB [] (by simp) w
    show ‖Φ w * g w‖ ≤ Bg * B
    rw [norm_mul]
    calc ‖Φ w‖ * ‖g w‖ ≤ B * Bg := mul_le_mul h1 (hBg w) (norm_nonneg _) hB
      _ = Bg * B := mul_comm _ _
  | append_singleton Ls L ih =>
    intro g hg
    have hL' : IsRealDir L := hL L (by simp)
    have hLs : ∀ L ∈ Ls, IsRealDir L := fun L' h' => hL L' (by simp [h'])
    obtain ⟨Ms1, C1, hC1, hM1, h1⟩ := ih hLs g hg
    have hg' := (hasDerivAt_and_isTheta hψ hL' hg).2
    obtain ⟨Ms2, C2, hC2, hM2, h2⟩ := ih hLs _ hg'
    refine ⟨Ms1.map (· ++ [L]) ++ Ms2, C1 + C2, add_nonneg hC1 hC2, ?_, ?_⟩
    · intro M hM L'' hL''
      rcases List.mem_append.1 hM with hM | hM
      · obtain ⟨M', hM', rfl⟩ := List.mem_map.1 hM
        rcases List.mem_append.1 hL'' with h | h
        · exact hM1 M' hM' L'' h
        · rw [List.mem_singleton.1 h]
          exact hL'
      · exact hM2 M hM L'' hL''
    · intro Φ hΦ B hB hΦB w
      have hΦ' := (hasDerivAt_and_isTheta isExpChar_one hL' hΦ).2
      have e : dHeisWord ψ S T (Ls ++ [L]) (Φ * g) =
          dHeisWord ψ S T Ls (dHeis 1 S T L Φ * g) + dHeisWord ψ S T Ls (Φ * dHeis ψ S T L g) := by
        rw [dHeisWord_concat, dHeis_one_mul hψ hL' hΦ hg,
          dHeisWord_add hψ hLs (isTheta_one_mul hΦ' hg) (isTheta_one_mul hΦ hg')]
      have b1 := h1 (dHeis 1 S T L Φ) hΦ' B hB (fun M hM w => by
        rw [← dHeisWord_concat]
        exact hΦB _ (List.mem_append_left _ (List.mem_map.2 ⟨M, hM, rfl⟩)) w) w
      have b2 := h2 Φ hΦ B hB (fun M hM w => hΦB M (List.mem_append_right _ hM) w) w
      rw [e, Pi.add_apply]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ C1 * B + C2 * B := add_le_add b1 b2
        _ = (C1 + C2) * B := by ring
