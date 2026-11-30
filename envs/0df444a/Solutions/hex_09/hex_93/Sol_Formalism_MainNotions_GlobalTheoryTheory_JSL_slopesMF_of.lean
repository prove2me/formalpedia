-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JSL.slopesMF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:25.459217+00:00
-- url     : https://prove2.me/submissions/79d9ede6-6c3b-4540-9cfe-cdfe669e1bb7

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_58.hex_f5.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSL_slopesM_at_of
import Theorems.hex_1f.hex_2a.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSL_jnt_pow_le_exp
import Theorems.hex_47.hex_17.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSL_jnt_sizes_slopes
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JSL
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cn cL : ℝ) (hcL : 0 ≤ cL)
    (h5 : flipTwoThree.ConclusionF5 Fm) (h6 : flipTwoThree.ConclusionF6 Fm)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      NumsL (Fm.D x i) (Fm.L x i) Cn cL ∧ WtsL (Fm.D x i) (Fm.L x i) Cn ∧
        ∀ u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u))
    (hT : ∃ Cc x0 : ℝ, 0 ≤ Cc ∧ ∀ x ≥ x0, ∀ (i : Fm.Ix x) u,
      Real.log (((Fm.D x i).mem u).A.T : ℝ) ≤ Cc * (Fm.D x i).R.m * (Fm.L x i).sc.L) :
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, SlopesM_at (Fm.L x i) C := by
  have heps : 0 < eps := by
    obtain ⟨i0⟩ := Fm.Ix_zero
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨xA, hA⟩ := jnt_pow_le_exp 14 (eps / 3) (by positivity)
  obtain ⟨C5, x5, h5⟩ := h5 Cn
  obtain ⟨C6, x6, h6⟩ := h6 Cn
  obtain ⟨xE, hE⟩ := hE
  obtain ⟨Cc, xT, hCc, hT⟩ := hT
  refine ⟨2 * Cc + max (max C5 C6) 0 * (12 + Cc + cL),
    max (max (max x5 x6) (max xE xT)) (max xA (max 2 (Fm.x1 + 1))),
    add_nonneg (by linarith) (mul_nonneg (le_max_right _ _) (by linarith)), fun x hx i => ?_⟩
  have hx5 : x5 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx6 : x6 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxE : xE ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxT : xT ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxA : xA ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2 : 2 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
    linarith
  obtain ⟨hN, hW, hCV⟩ := hE x hxE i
  have hsx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hse : (Fm.L x i).sc.eps = eps := Fm.L_eps x i
  have hX : (Fm.L x i).sc.x ^ 14 ≤ (Fm.L x i).sc.X' := by
    unfold Scale.X'
    rw [hsx, hse]
    exact hA x hxA
  obtain ⟨s1, s2, s3⟩ := jnt_sizes_slopes _ (Fm.L x i) (Fm.sizes x hx1 i) (by rw [hsx]; exact hx2) hX
  have h5' : flipTwoThree.Conclusion5 (Fm.D x i) Cn C5 (Fm.L x i).sc.x := by rw [hsx]; exact h5 x hx5 hx1 i
  have h6' : flipTwoThree.Conclusion6 (Fm.D x i) Cn C6 (Fm.L x i).sc.x := by rw [hsx]; exact h6 x hx6 hx1 i
  exact slopesM_at_of _ _ Cn C5 C6 cL Cc h5' h6' hN hW (fun u => (hCV u).some) hcL hCc
    (hT x hxT i) s1 s2 s3
end Formalism.MainNotions.GlobalTheoryTheory.JSL
