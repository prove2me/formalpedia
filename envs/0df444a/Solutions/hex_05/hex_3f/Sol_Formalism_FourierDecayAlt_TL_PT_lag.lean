-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.PT.lag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:51:12.968805+00:00
-- url     : https://prove2.me/submissions/75116408-118f-438a-9796-b6ed3980b811

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Theorems.hex_a4.hex_51.Thm_Formalism_FourierDecayAlt_TL_PT_coef
import Theorems.hex_4e.hex_04.Thm_Formalism_FourierDecayAlt_P_ChebyshevExtremalPolynomials_sum_lagCo_mul_pow
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.TL
namespace PT
theorem _root_.solution {d : ℕ} {f : ℂ → A} {c : A} (h : PT d f c) :
    c = ∑ s : Fin (d + 1), ((F7.lagCo (fun j : Fin (d + 1) => ((j : ℕ) : ℝ)) s : ℝ) : ℂ) • f ((s : ℕ) : ℂ) := by
  obtain ⟨a, ha, hf⟩ := h.coef
  have hy : Function.Injective (fun j : Fin (d + 1) => ((j : ℕ) : ℝ)) := fun i j hij =>
    Fin.ext (by simpa using hij)
  have key : ∀ j : Fin (d + 1), ∑ s : Fin (d + 1), (((F7.lagCo (fun j : Fin (d + 1) => ((j : ℕ) : ℝ)) s : ℝ) : ℂ) *
      (((s : ℕ) : ℂ)) ^ (j : ℕ)) = if (j : ℕ) = d then 1 else 0 := by
    intro j
    have h1 := Formalism.FourierDecayAlt.P.ChebyshevExtremalPolynomials.sum_lagCo_mul_pow _ hy (j : ℕ) (Nat.lt_succ_iff.1 j.isLt)
    have h2 : ((∑ s, F7.lagCo (fun j : Fin (d + 1) => ((j : ℕ) : ℝ)) s * ((s : ℕ) : ℝ) ^ (j : ℕ) : ℝ) : ℂ) =
        ((if (j : ℕ) = d then 1 else 0 : ℝ) : ℂ) := by rw [h1]
    push_cast at h2
    rw [h2]
    split_ifs <;> simp
  symm
  simp_rw [hf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single (Fin.last d)]
  · rw [key, if_pos (by simp), one_smul, ha]
  · intro j _ hj
    rw [key, if_neg, zero_smul]
    intro hjd
    exact hj (Fin.ext (by simpa using hjd))
  · intro h0
    exact absurd (Finset.mem_univ _) h0
end PT
end Formalism.FourierDecayAlt.TL
