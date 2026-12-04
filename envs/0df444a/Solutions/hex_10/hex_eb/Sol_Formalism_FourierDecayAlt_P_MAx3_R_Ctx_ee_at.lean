-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Ctx.ee_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:34.039127+00:00
-- url     : https://prove2.me/submissions/262f2fd7-5ece-4323-8f7a-d18b547798a7

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_32.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_slots_nodup
import Theorems.hex_11.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_letters_plus
import Theorems.hex_8d.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_plusWord_letters_plus
import Theorems.hex_8e.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx3_R_plusWord_slots_nodup
import Theorems.hex_5d.hex_22.Thm_Formalism_FourierDecayAlt_P_MAx3_R_xC_real
import Theorems.hex_dd.hex_19.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ofWord_inv
import Theorems.hex_bb.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ee_form
import Theorems.hex_4f.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_mid_I
import Theorems.hex_6f.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_xpoly_ne
import Theorems.hex_3e.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx2_mem_wordP
import Theorems.hex_15.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx2_pairwise_wordP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
namespace Ctx
theorem _root_.solution (h : Ctx P l α β Lb Ntot w Y s) (L : R.LevelData (A P (DQ P)) P.r) (hL : IsModelLevel P (DQ P) L)
    (Z : ℝ) (hZm : α + (β - α) / 3 ≤ Z ∧ Z ≤ β - (β - α) / 3) (hZfar : ∀ p ∈ w, Lb ≤ Z - p) :
    (frW P l L w).ee (Z : ℂ) = eeF P w L (Z : ℂ) := by
  have hwI : ∀ p ∈ w, p ∈ Set.Icc α β := fun p hp => h.mid_I p (h.hwm p hp)
  have hcutW : M.CutWord P l (wordP w) := by
    refine ⟨plusWord_slots_nodup w, fun a ha => ?_, MAx2.pairwise_wordP ?_⟩
    · obtain ⟨p, hp, e⟩ := MAx2.mem_wordP ha
      rw [e]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact h.hcut p (hwI p hp)⟩
    · exact h.hord.imp fun hh => by rw [abs_of_pos (by linarith [h.hL2])]; linarith [h.hL2]
  have hpts : ∀ a ∈ wordP w, ∀ jj, a.pt ≠ gJ P jj := by
    intro a ha jj e
    obtain ⟨p, hp, ep⟩ := MAx2.mem_wordP ha
    rw [ep, gJ] at e
    have e' : p = -M.rho P jj.2 ((jj.1 : ℕ) + 1) := by exact_mod_cast e
    have hne := (h.xpoly_ne jj.2 p (hwI p hp)).1
    apply hne
    apply Finset.prod_eq_zero (i := (jj.1 : ℕ) + 1) (by have := jj.1.isLt; simp only [mem_Icc]; omega)
    rw [e']; ring
  have hZI := h.mid_I Z hZm
  have hinv : ∀ Z' : ℝ, Z' ∈ Set.Icc α β ∨ Z' - 1 ∈ Set.Icc α β → (∀ p ∈ w, Lb ≤ Z' - p ∨ Lb + 1 ≤ Z' - p) →
      (Z' : ℂ) ∈ (ofWord L (startM P (DQ P) l) (wordP w)).inv := by
    intro Z' hZ' hfar'
    apply ofWord_inv L _ (wordP w) (plusWord_letters_plus w)
    · intro π
      rw [xC_real]
      rcases hZ' with hZ' | hZ'
      · exact_mod_cast (h.xpoly_ne π Z' hZ').1
      · have := (h.xpoly_ne π (Z' - 1) hZ').2
        rw [sub_add_cancel] at this
        exact_mod_cast this
    · intro a ha
      obtain ⟨p, hp, ep⟩ := MAx2.mem_wordP ha
      rw [ep]
      have hd : 2 < Z' - p := by rcases hfar' p hp with hh | hh <;> linarith [h.hL2]
      constructor
      · intro e; have : Z' - p = 0 := by exact_mod_cast e
        linarith
      · intro e; have : Z' - p = 1 := by exact_mod_cast e
        linarith
  have hne : ∀ jj, (Z : ℂ) ≠ gJ P jj := by
    intro jj e
    rw [gJ] at e
    have e' : Z = -M.rho P jj.2 ((jj.1 : ℕ) + 1) := by exact_mod_cast e
    have hne := (h.xpoly_ne jj.2 Z hZI).1
    apply hne
    apply Finset.prod_eq_zero (i := (jj.1 : ℕ) + 1) (by have := jj.1.isLt; simp only [mem_Icc]; omega)
    rw [e']; ring
  have h1 : (Z : ℂ) + 1 = ((Z + 1 : ℝ) : ℂ) := by push_cast; ring
  have hi0 := hinv Z (Or.inl hZI) fun p hp => Or.inl (hZfar p hp)
  have hZ1 : Z + 1 - 1 ∈ Set.Icc α β := by rw [add_sub_cancel_right]; exact hZI
  have hi1 := hinv (Z + 1) (Or.inr hZ1) fun p hp => Or.inr (by linarith [hZfar p hp])
  rw [← h1] at hi1
  exact ee_form P l L h.hOK h.hl1 h.hlk hL w hcutW hpts (Z : ℂ) hi0 hi1 hne
end Ctx
end Formalism.FourierDecayAlt.P.MAx3.R
