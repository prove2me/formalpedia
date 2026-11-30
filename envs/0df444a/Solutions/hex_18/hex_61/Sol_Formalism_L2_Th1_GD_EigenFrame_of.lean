-- Prove2me | solution 1 for Formalism.L2.Th1.GD.EigenFrame_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:21.276257+00:00
-- url     : https://prove2.me/submissions/b9ae46f0-325d-4e24-989d-9961b8b04bea

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_16.hex_12.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFrameEOf
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_51.hex_0b.Thm_Formalism_L2_Th1_G_eigenSplit
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
namespace Formalism.L2.Th1.GD
theorem _root_.solution (hB : GramBasic) (hC : EigenCompat) : EigenFrame := by
  intro a b c d ha hd lam hlam hcm n _ _ h Λ g hg p _ ι hidx J _ v hv H _ _ N0 N1 A u hA Xo T T' chi chi'
    hadj hpres hchi' hT hT' hsep hnorm
  have hth0 : ι (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) ≠ 0 := by
    have h1 : Complex.I * ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      have h2 : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
      exact_mod_cast h2.ne'
    exact (map_ne_zero_iff ι ι.injective).2 h1
  generalize hth : ι (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) = th at hth0 hnorm ⊢
  have hBx := fun x y => hB a b c d ha hd lam hlam hcm n h Λ g hg p ι hidx J v hv
    (fun j => A j x) (fun j => A j y) (fun j => hA j x) (fun j => hA j y)
  rw [hth] at hBx
  obtain ⟨BB, hBB⟩ : ∃ BB : ((Bool × H) × Fin N0 × Fin N1) → ((Bool × H) × Fin N0 × Fin N1) → ℂ_[p],
      ∀ x y, BB x y = ∑ j, ∑ k, A j x * ι (hOK (cmL a b d ha hd lam hlam) h (v j) (v k)) * A k y :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hBB] at hBx hnorm
  have hcomp : ∀ e x y, ‖(chi e x.1 - chi' e y.1) * BB x y‖ ≤ ‖th‖ := by
    intro e x y
    obtain ⟨ε, hε, heq⟩ := hC a b c d ha hd lam hlam hcm n h Λ g hg p ι hidx J v hv (T e) (T' e) (hadj e)
      (hpres e) (fun j => A j x) (fun j => A j y) (chi e x.1) (chi' e y.1) (fun j => hA j x)
      (fun j => hA j y) (hchi' e y.1) (hT e x) (hT' e y)
    rw [hBB, heq, hth, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hε
  obtain ⟨q1, hq1, hsplit⟩ := Formalism.L2.Th1.G.eigenSplit ℂ_[p] ((Bool × H) × Fin N0 × Fin N1) (Bool × H) Xo
    (fun x => x.1) (fun τ => (!τ.1, τ.2)) BB th chi chi' hth0 (fun x y => (hBx x y).1) hcomp hsep
  have main : ∀ x y, ∃ e : ℂ_[p], ‖e‖ ≤ 1 ∧
      BB x y = (if x.1.2 = y.1.2 ∧ x.2 = y.2 ∧ x.1.1 ≠ y.1.1 then u x.1.2 else 0) + th * e := by
    intro x y
    by_cases hxy : y.1 = (!x.1.1, x.1.2)
    · obtain ⟨⟨bx, t⟩, ab⟩ := x
      obtain ⟨⟨by', t'⟩, ab'⟩ := y
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      cases bx
      · obtain ⟨e, he, heq⟩ := hnorm t' ab ab'
        refine ⟨e, he, ?_⟩
        simp only [Bool.not_false]
        rw [heq]
        simp
      · obtain ⟨e, he, heq⟩ := hnorm t' ab' ab
        obtain ⟨e2, he2, hsym⟩ := (hBx ((true, t'), ab) ((false, t'), ab')).2.1
        refine ⟨e + e2, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he he2), ?_⟩
        simp only [Bool.not_true]
        rw [sub_eq_iff_eq_add.1 hsym, heq]
        simp only [eq_comm (a := ab') (b := ab)]
        simp
        ring
    · have h1 := hsplit x y
      simp only [if_neg hxy, zero_add] at h1
      refine ⟨q1 x y, hq1 x y, ?_⟩
      rw [if_neg, zero_add]
      · exact h1
      · rintro ⟨h2, _, h3⟩
        apply hxy
        refine Prod.ext ?_ h2.symm
        simp only
        revert h3
        cases x.1.1 <;> cases y.1.1 <;> simp
  choose q hq hqe using main
  refine ⟨q, hv, hA, hq, ?_⟩
  intro x y
  exact (hBB x y).symm.trans (hqe x y)
end Formalism.L2.Th1.GD
