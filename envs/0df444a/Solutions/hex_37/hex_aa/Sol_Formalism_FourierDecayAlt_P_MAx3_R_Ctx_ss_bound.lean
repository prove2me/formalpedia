-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Ctx.ss_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:03:00.226248+00:00
-- url     : https://prove2.me/submissions/bce68da8-597e-42b0-9bfd-bbf39e8ea067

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
import Theorems.hex_d9.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_core_SS
import Theorems.hex_c2.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sides
import Theorems.hex_c7.hex_50.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sparse_bound
import Theorems.hex_77.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ixOf_inj
import Theorems.hex_d5.hex_e3.Thm_Formalism_FourierDecayAlt_P_MAx3_R_up_relation_source_unique
import Theorems.hex_45.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx3_R_up_tgt
import Theorems.hex_d0.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dSS_sparse
import Theorems.hex_db.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_twelve_le_window
import Theorems.hex_3b.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_sides
import Theorems.hex_00.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_ss_entry
import Theorems.hex_20.hex_8a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_weights_nonneg
import Theorems.hex_93.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sep_of_up
import Theorems.hex_83.hex_55.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_summand_nonneg
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
set_option maxHeartbeats 800000
namespace Formalism.FourierDecayAlt.P.MAx3.R
namespace Ctx
theorem _root_.solution (h : Ctx P l α β Lb Ntot w Y s) (q : Qp P.r P.TT) (v : Iota P w.length → ℂ) :
    ∑ i, dwW P l (Y :: w) q (true, i) * ‖∑ i', dSS P w Y (Y + s) q (ixOf P w.length i).1 (ixOf P w.length i').1
      (ixOf P w.length i).2 (ixOf P w.length i').2 * v i'‖ ^ 2 ≤
      88 * Real.exp 7 * ∑ i', dwW P l (Y :: w) q (false, i') * ‖v i'‖ ^ 2 := by
  classical
  have hform : ∀ i, ∑ i', dSS P w Y (Y + s) q (ixOf P w.length i).1 (ixOf P w.length i').1
      (ixOf P w.length i).2 (ixOf P w.length i').2 * v i' =
      ∑ m ∈ (univ : Finset (Fin (P.k - 1))), ∑ i',
        (if (ixOf P w.length i).1 = (ixOf P w.length i').1 ∧
            M.Up P ((m : ℕ) + 1) (ixOf P w.length i').2 (ixOf P w.length i).2 then
          (((Y : ℂ) - gJ P (m, (ixOf P w.length i).2))⁻¹ - (((Y + s : ℝ) : ℂ) - gJ P (m, (ixOf P w.length i).2))⁻¹) *
            multS (wordP w) (gJ P (m, (ixOf P w.length i).2)) (ixOf P w.length i).1 *
            (phase P q * ((Real.sqrt (M.Nrm P ((m : ℕ) + 1) (ixOf P w.length i').2) : ℝ) : ℂ))
        else 0) * v i' := by
    intro i
    simp_rw [dSS_sparse, sum_mul]
    rw [sum_comm]
  simp_rw [hform]
  have hI := h.twelve_le_window
  obtain ⟨hk1, hkl⟩ := And.intro h.hOK.k_pos h.hlk
  refine sparse_bound (ι := Iota P w.length) (α := Fin (P.k - 1)) univ
    (fun (m : Fin (P.k - 1)) (i i' : Iota P w.length) => (ixOf P w.length i).1 = (ixOf P w.length i').1 ∧
      M.Up P ((m : ℕ) + 1) (ixOf P w.length i').2 (ixOf P w.length i).2)
    (fun m i i₁ i₂ h1 h2 => ixOf_inj P _ _ _ (Prod.ext (h1.1.symm.trans h2.1) (up_relation_source_unique P _ _ _ _ h1.2 h2.2)))
    (fun m i₁ i₂ i' h1 h2 => ixOf_inj P _ _ _ (Prod.ext (h1.1.trans h2.1.symm) (up_tgt P _ _ _ _ h1.2 h2.2)))
    _ _ _ (fun (m : Fin (P.k - 1)) (i' : Iota P w.length) => if ∃ πt, M.Up P ((m : ℕ) + 1) (ixOf P w.length i').2 πt then
        4 * Real.exp 7 * Lb ^ 2 * summand P (ixOf P w.length i').2 Y ((m : ℕ) + 1) else 0)
    (fun i => (h.weights_nonneg q i).1) (fun i => (h.weights_nonneg q i).2) ?_ ?_ (88 * Real.exp 7) ?_ v
  · intro m _ i i' hPr
    rw [if_pos ⟨_, hPr.2⟩]
    exact h.ss_entry q i i' m hPr.1 hPr.2
  · intro m i'
    split_ifs
    · have hm : (m : ℕ) + 1 ∈ Icc 1 (P.k - 1) := by have := m.isLt; simp only [mem_Icc]; omega
      have := h.summand_nonneg (ixOf P w.length i').2 _ hm
      positivity
    · exact le_refl _
  · intro i'
    set πs := (ixOf P w.length i').2
    obtain ⟨hf, hg⟩ := h.sides πs
    let emb : Fin (P.k - 1) ↪ ℕ := ⟨fun (m : Fin (P.k - 1)) => (m : ℕ) + 1, fun a b e => Fin.ext (by simpa using e)⟩
    set V : Finset ℕ := ((univ : Finset (Fin (P.k - 1))).filter
      fun (m : Fin (P.k - 1)) => ∃ πt, M.Up P ((m : ℕ) + 1) πs πt).map emb
    have hV : V ⊆ Icc 1 (P.k - 1) := by
      intro x hx
      simp only [V, mem_map, mem_filter] at hx
      obtain ⟨m, _, rfl⟩ := hx
      have := m.isLt; rw [mem_Icc]; show 1 ≤ (m : ℕ) + 1 ∧ (m : ℕ) + 1 ≤ P.k - 1; omega
    have hsep : ∀ m ∈ V, ∀ j ∈ Icc 1 (P.k - 1), 1 ≤ |(-M.rho P πs m - 1) - -M.rho P πs j| := by
      intro x hx
      simp only [V, mem_map, mem_filter] at hx
      obtain ⟨m, ⟨_, πt, hup⟩, rfl⟩ := hx
      exact sep_of_up P h.hOK πs πt _ (by have := m.isLt; rw [mem_Icc]; show 1 ≤ (m : ℕ) + 1 ∧ (m : ℕ) + 1 ≤ P.k - 1; omega) hup
    have hcore := core_SS hk1 h.hl1 hkl (by linarith) hf hg (fun j => by ring) Y h.hYm.1 h.hYm.2 V hV hsep
    have hsum : ∑ m : Fin (P.k - 1), (if ∃ πt, M.Up P ((m : ℕ) + 1) πs πt then
        4 * Real.exp 7 * Lb ^ 2 * summand P πs Y ((m : ℕ) + 1) else 0) =
        4 * Real.exp 7 * Lb ^ 2 * ∑ x ∈ V, summand P πs Y x := by
      rw [sum_map, mul_sum, sum_filter]
      rfl
    rw [hsum]
    have hcore' : ∑ x ∈ V, summand P πs Y x ≤ 132 / (β - α) ^ 2 := hcore
    have hcard : ((univ : Finset (Fin (P.k - 1))).card : ℝ) * Lb ≤ β - α := by
      rw [card_univ, Fintype.card_fin]
      have := h.hn
      have hL0 : 0 ≤ Lb := by linarith [h.hL2]
      have : ((P.k - 1 : ℕ) : ℝ) ≤ ((P.k + 2 * P.r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    have h6L : 6 * Lb ≤ β - α := by
      have h1 : (1 : ℝ) ≤ Ntot := by exact_mod_cast h.hNpos
      nlinarith [h.h6, h.hL2]
    have hI0 : 0 < β - α := by linarith
    have hsn : 0 ≤ ∑ x ∈ V, summand P πs Y x := sum_nonneg fun x hx => h.summand_nonneg πs x (hV hx)
    set C := ((univ : Finset (Fin (P.k - 1))).card : ℝ)
    have hC0 : 0 ≤ C := Nat.cast_nonneg _
    have hL0 : 0 ≤ Lb := by linarith [h.hL2]
    calc C * (4 * Real.exp 7 * Lb ^ 2 * ∑ x ∈ V, summand P πs Y x)
        ≤ C * (4 * Real.exp 7 * Lb ^ 2 * (132 / (β - α) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore' (by positivity)) hC0
      _ = 528 * Real.exp 7 * ((C * Lb) * Lb) / (β - α) ^ 2 := by ring
      _ ≤ 528 * Real.exp 7 * ((β - α) * ((β - α) / 6)) / (β - α) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hcard (by linarith) hL0 hI0.le
      _ = 88 * Real.exp 7 := by field_simp; ring
end Ctx
end Formalism.FourierDecayAlt.P.MAx3.R
