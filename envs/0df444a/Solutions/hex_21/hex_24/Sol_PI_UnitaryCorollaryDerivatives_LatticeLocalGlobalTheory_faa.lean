-- Prove2me | solution 1 for PI.UnitaryCorollaryDerivatives.LatticeLocalGlobalTheory.faa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:56.977802+00:00
-- url     : https://prove2.me/submissions/9f9a48f5-d3fe-430a-90d7-488e22eb1dd2

import Definitions.hex_e6.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CoreStar
import Definitions.hex_2b.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CompCA
import Definitions.hex_f6.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CompactCurveEstimate
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_82.hex_64.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_cw_perm
import Theorems.hex_c8.hex_97.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_gN_nn
import Theorems.hex_aa.hex_18.Thm_P2M_PI_UnitaryCorollaryDerivatives_CCA_Dw_add__1dc732627764
import Theorems.hex_10.hex_d2.Thm_PI_UnitaryCorollaryDerivatives_CCA_Dw_clm
import Theorems.hex_16.hex_b7.Thm_PI_UnitaryCorollaryDerivatives_CCA_Dw_snoc
import Theorems.hex_13.hex_d0.Thm_PI_UnitaryCorollaryDerivatives_CCA_Dx_comp
import Theorems.hex_6b.hex_c1.Thm_PI_UnitaryCorollaryDerivatives_CCA_leibC
import Theorems.hex_c7.hex_3a.Thm_PI_UnitaryCorollaryDerivatives_CCA_norm_imC
import Theorems.hex_e2.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_CCA_norm_reC
import Theorems.hex_c0.hex_39.Thm_PI_UnitaryCorollaryDerivatives_CCA_sm_Dx
import Theorems.hex_5d.hex_b9.Thm_PI_UnitaryCorollaryDerivatives_CCA_sm_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
open PI PI.UnitaryCorollaryDerivatives
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UnitaryCorollaryDerivatives.LatticeLocalGlobalTheory
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CCA
variable {k r : ℕ}
namespace PI.UnitaryCorollaryDerivatives.LatticeLocalGlobalTheory
theorem _root_.solution (n : ℕ) (cost : B.Mat k r → ℕ) (ψ : B.Mat k r → ℂ) (hψ : ContDiff ℝ ∞ ψ) (K : Set ℂ)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (H : ∀ w, Good k r n w → w ≠ [] → ∀ g ∈ GV k r, ψ g ∈ K → ‖Dw w ψ g‖ ≤ C₀ * gN g ^ cw cost w) :
    ∀ m : ℕ, ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ w, Good k r n w → w.length ≤ m → ∀ g ∈ GV k r, ψ g ∈ K →
        ‖Dw w (fun g => χ (ψ g)) g‖ ≤ C * gN g ^ cw cost w := by
  intro m
  induction m with
  | zero =>
    intro χ hχ hχc
    obtain ⟨c, hc⟩ := hχ.continuous.bounded_above_of_compact_support hχc
    refine ⟨max c 0, le_max_right _ _, fun w _ hw g _ _ => ?_⟩
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    subst this
    simp only [Dw, List.foldr_nil, cw, List.map_nil, List.sum_nil, pow_zero, mul_one]
    exact (hc _).trans (le_max_left _ _)
  | succ m ih =>
    intro χ hχ hχc
    obtain ⟨K₀, hK₀, h₀⟩ := ih χ hχ hχc
    obtain ⟨K₁, hK₁, h₁⟩ := ih _ (sm_fd hχ 1) (hχc.fderiv_apply (𝕜 := ℝ) 1)
    obtain ⟨K₂, hK₂, h₂⟩ := ih _ (sm_fd hχ Complex.I) (hχc.fderiv_apply (𝕜 := ℝ) Complex.I)
    refine ⟨max K₀ (2 ^ m * ((K₁ + K₂) * C₀)), le_max_of_le_left hK₀, fun w hw hlen g hg hgK => ?_⟩
    have hgN := gN_nn g
    rcases Nat.lt_or_ge w.length (m + 1) with hlt | hge
    · exact (h₀ w hw (by omega) g hg hgK).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hgN _))
    · obtain ⟨w', x, rfl⟩ : ∃ w' x, w = w' ++ [x] := by
        rcases List.eq_nil_or_concat w with h0 | ⟨w', x, hx⟩
        · subst h0; simp at hge
        · exact ⟨w', x, by rw [hx, List.concat_eq_append]⟩
      have hlen' : w'.length = m := by simp at hlen hge; omega
      rw [Dw_snoc, Dx_comp x hχ hψ]
      have hA : ContDiff ℝ ∞ (fun g => fderiv ℝ χ (ψ g) 1) := (sm_fd hχ 1).comp hψ
      have hB : ContDiff ℝ ∞ (fun g => fderiv ℝ χ (ψ g) Complex.I) := (sm_fd hχ Complex.I).comp hψ
      have hR : ContDiff ℝ ∞ (fun g => reC (Dx x ψ g)) := reC.contDiff.comp (sm_Dx x hψ)
      have hI : ContDiff ℝ ∞ (fun g => imC (Dx x ψ g)) := imC.contDiff.comp (sm_Dx x hψ)
      rw [Dw_add' w' (hA.mul hR) (hB.mul hI)]
      have key : ∀ (L : ℂ →L[ℝ] ℂ), (∀ z, ‖L z‖ ≤ ‖z‖) → ∀ (v : ℂ) (Kv : ℝ), 0 ≤ Kv →
          (∀ w₁, Good k r n w₁ → w₁.length ≤ m →
            ‖Dw w₁ (fun g => fderiv ℝ χ (ψ g) v) g‖ ≤ Kv * gN g ^ cw cost w₁) →
          ‖Dw w' (fun g => fderiv ℝ χ (ψ g) v * L (Dx x ψ g)) g‖ ≤
            2 ^ m * (Kv * C₀) * gN g ^ cw cost (w' ++ [x]) := by
        intro L hL v Kv hKv hv
        have hM := leibC g w' (fun g => fderiv ℝ χ (ψ g) v) (fun g => L (Dx x ψ g))
          ((sm_fd hχ v).comp hψ) (L.contDiff.comp (sm_Dx x hψ)) (Kv * C₀ * gN g ^ cw cost (w' ++ [x])) (by
            intro w₁ w₂ s1 s2 hp
            have hG1 : Good k r n w₁ := hw.sub (s1.trans (List.sublist_append_left _ _))
            have hG2 : Good k r n (w₂ ++ [x]) := hw.sub (s2.append (List.Sublist.refl _))
            have hl1 : w₁.length ≤ m := by have := s1.length_le; omega
            have e1 := hv w₁ hG1 hl1
            have e2 := H (w₂ ++ [x]) hG2 (by simp) g hg hgK
            rw [Dw_snoc] at e2
            rw [Dw_clm w₂ L (sm_Dx x hψ)]
            have hcs : cw cost w₁ + cw cost (w₂ ++ [x]) = cw cost (w' ++ [x]) :=
              cw_perm cost (by rw [← List.append_assoc]; exact hp.append_right [x])
            calc _ ≤ (Kv * gN g ^ cw cost w₁) * (C₀ * gN g ^ cw cost (w₂ ++ [x])) :=
                  mul_le_mul e1 ((hL _).trans e2) (norm_nonneg _) (mul_nonneg hKv (pow_nonneg hgN _))
              _ = Kv * C₀ * gN g ^ cw cost (w' ++ [x]) := by rw [← hcs, pow_add]; ring)
        calc _ ≤ 2 ^ w'.length * (Kv * C₀ * gN g ^ cw cost (w' ++ [x])) := hM
          _ = _ := by rw [hlen']; ring
      have t1 := key reC norm_reC 1 K₁ hK₁ (fun w₁ hG hl => h₁ w₁ hG hl g hg hgK)
      have t2 := key imC norm_imC Complex.I K₂ hK₂ (fun w₁ hG hl => h₂ w₁ hG hl g hg hgK)
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ 2 ^ m * (K₁ * C₀) * gN g ^ cw cost (w' ++ [x]) +
            2 ^ m * (K₂ * C₀) * gN g ^ cw cost (w' ++ [x]) := add_le_add t1 t2
        _ = (2 ^ m * ((K₁ + K₂) * C₀)) * gN g ^ cw cost (w' ++ [x]) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hgN _)
end PI.UnitaryCorollaryDerivatives.LatticeLocalGlobalTheory
