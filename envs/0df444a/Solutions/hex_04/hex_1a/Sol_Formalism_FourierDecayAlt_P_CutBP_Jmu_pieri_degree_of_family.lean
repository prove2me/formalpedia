-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.pieri_degree_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:44:28.326559+00:00
-- url     : https://prove2.me/submissions/4266fb24-42b6-454c-b996-02d045c61c82

import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
import Theorems.hex_36.hex_24.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_J_eq_zero_of_not_present
import Theorems.hex_b1.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_norm_sq_zero_function
import Theorems.hex_f9.hex_87.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_V_zero_fun
import Theorems.hex_5b.hex_c8.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_add_le
import Theorems.hex_71.hex_ae.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_eI_eq_card
import Theorems.hex_c6.hex_42.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu
theorem _root_.solution (p : KB.Pl P Wp Wq) (F : JFam P.k P.r Wp Wq) (lam0 : Fin (2 * P.r + P.k + 1) → ℤ)
    (tau : (Fin (2 * P.r + P.k + 1) → ℤ) → Finset (Fin (2 * P.r + P.k + 1)) → ℂ) (c0 q0 : ℕ) (H : ℝ)
    (hc0 : P.r + 1 ≤ c0) (hN : NormDeg p F lam0 q0) (hpos : DegPos p F lam0 q0) (hR : DegRatio p F lam0 q0)
    (hP0 : Present F lam0) : PieriDegreeConditions p (pieriDataOfFamily p F lam0 tau c0 q0 H) := by
  obtain ⟨c, hc, hN⟩ := hN
  have hz := J_eq_zero_of_not_present p.T.base F
  refine ⟨?_, fun μ hμ => ⟨?_, ?_⟩, ?_⟩
  · show 0 < TBB.jN2 p (F.J p.T.base lam0)
    have h0 : LatticeNorms.N1 (lam0 - lam0) ≤ q0 := by rw [sub_self, LatticeNorms.n1_zero]; exact Nat.zero_le _
    rw [hN lam0 h0 hP0]
    exact ENNReal.ofReal_pos.2 (mul_pos hc (hpos lam0 h0 hP0))
  · show TBB.jN2 p (F.J p.T.base μ) < ⊤
    by_cases hp : Present F μ
    · rw [hN μ hμ hp]
      exact ENNReal.ofReal_lt_top
    · rw [hz μ hp, norm_sq_zero_function]
      exact ENNReal.zero_lt_top
  · intro h0 cc _ _
    show p.V (F.J p.T.base μ) _ = 0
    by_cases hp : Present F μ
    · exfalso
      change TBB.jN2 p (F.J p.T.base μ) = 0 at h0
      rw [hN μ hμ hp] at h0
      exact (ENNReal.ofReal_pos.2 (mul_pos hc (hpos μ hμ hp))).ne' h0
    · rw [hz μ hp]
      exact V_zero_fun p _
  · show ∀ μ : Fin (2 * P.r + P.k + 1) → ℤ, LatticeNorms.N1 (μ - lam0) + c0 ≤ q0 → TBB.jN2 p (F.J p.T.base μ) ≠ 0 →
      ∀ I ∈ powersetCard (P.r + 1) (univ : Finset (Fin (2 * P.r + P.k + 1))),
        TBB.jN2 p (F.J p.T.base (μ + LatticeNorms.eI I)) ≤
          ENNReal.ofReal ((Real.exp 1 * ((2 * P.r + P.k + 1 : ℕ) : ℝ)) ^ (P.r + 1)) * TBB.jN2 p (F.J p.T.base μ)
    intro μ hμ hne I hI
    have hp : Present F μ := by
      by_contra hp
      rw [hz μ hp, norm_sq_zero_function] at hne
      exact hne rfl
    have hcard : I.card = P.r + 1 := (mem_powersetCard.1 hI).2
    have hμ' : LatticeNorms.N1 (μ - lam0) ≤ q0 := by omega
    have hI' : LatticeNorms.N1 (μ + LatticeNorms.eI I - lam0) ≤ q0 := by
      have e : μ + LatticeNorms.eI I - lam0 = (μ - lam0) + LatticeNorms.eI I := by abel
      have h1 := LatticeNorms.n1_add_le (μ - lam0) (LatticeNorms.eI I)
      rw [LatticeNorms.n1_eI_eq_card, hcard] at h1
      rw [e]
      omega
    by_cases hq : Present F (μ + LatticeNorms.eI I)
    · have hd := hR μ I hcard hμ' hI' hp hq
      have hE : 0 ≤ (Real.exp 1 * ((2 * P.r + P.k + 1 : ℕ) : ℝ)) ^ (P.r + 1) := by positivity
      rw [hN _ hI' hq, hN μ hμ' hp, ← ENNReal.ofReal_mul hE]
      apply ENNReal.ofReal_le_ofReal
      calc c * (F.A (μ + LatticeNorms.eI I)).deg p.T.base.μG
          ≤ c * ((Real.exp 1 * ((2 * P.r + P.k + 1 : ℕ) : ℝ)) ^ (P.r + 1) * (F.A μ).deg p.T.base.μG) :=
            mul_le_mul_of_nonneg_left hd hc.le
        _ = _ := by ring
    · rw [hz _ hq, norm_sq_zero_function]
      exact bot_le
end Formalism.FourierDecayAlt.P.CutBP.Jmu
