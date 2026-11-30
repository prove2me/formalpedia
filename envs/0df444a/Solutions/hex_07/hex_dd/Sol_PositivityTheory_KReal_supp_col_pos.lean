-- Prove2me | solution 1 for PositivityTheory.KReal.supp_col_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:44.05948+00:00
-- url     : https://prove2.me/submissions/778fdfc5-09b3-4f94-9bc2-cf638f54f40c

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_93.hex_a9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSupp
import Theorems.hex_b9.hex_38.Thm_PositivityTheory_KReal_supp_gen_pos
import Theorems.hex_12.hex_a6.Thm_PositivityTheory_KReal_supp_lp
import Theorems.hex_e4.hex_3b.Thm_PositivityTheory_KReal_supp_gR
import Theorems.hex_dd.hex_03.Thm_PI_FJMP_monomialRightWeight_eq_weight_sub
import Theorems.hex_4d.hex_d1.Thm_PI_FJMP_ne_of_posC
import Theorems.hex_55.hex_b8.Thm_PI_FJMX_monomialRightWeight_eq_weight_sub
import Theorems.hex_c0.hex_1e.Thm_PI_FJM_rightDiagonalActionFormula
import Theorems.hex_fd.hex_0e.Thm_PI_WFJM_ne_of_posC
import Theorems.hex_23.hex_42.Thm_PI_WFJM_rightDiagonalActionFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ} {ν : Ix r s → ℚ} {g : Pol p q r s}
namespace PositivityTheory.KReal
theorem _root_.solution (hg : IsHW (fockAct2 p q r s) ν g) {N : ℕ} (d : Ix r s) (ρ : Fin N → Ix p q)
    (hρ : ∀ a, linePos ((a, d) : Ln p q r s) = true ↔ ∃ i, ρ i = a) (hρi : Function.Injective ρ)
    (κ : Fin N → Ix r s) (hκ : Function.Injective κ) (hκd : ∀ j, posC (κ j) d) :
    shiftNu (cPair p q) ν d ≤ 0 := by
  have hg' : g ≠ 0 ∧ g ∈ hwSub (fockAct2 p q r s) ν := hg
  obtain ⟨e, he, hsw⟩ := supp_gen_pos (fun a : Ix p q => linePos ((a, d) : Ln p q r s)) ρ hρ hρi
    (fun j a => ((a, κ j) : Ln p q r s)) (fun a => ((a, d) : Ln p q r s))
    (by
      rintro ⟨j1, i1⟩ ⟨j2, i2⟩ h
      simp only [Prod.mk.injEq] at h
      rw [hρi h.1, hκ h.2])
    (fun j c c' h => PI.FJMP.ne_of_posC (hκd j) (congrArg Prod.snd h))
    (fun a b h => congrArg Prod.fst h) g hg'.1
    (by
      intro j
      have h := supp_gR hg (hκd j)
      have hl : (fun a : Ix p q => linePos ((a, κ j) : Ln p q r s))
          = fun a => linePos ((a, d) : Ln p q r s) := by
        funext a
        exact (supp_lp (hκd j) a).symm
      rw [hl] at h
      exact h)
  have hw := PI.FJMP.monomialRightWeight_eq_weight_sub PI.FJM.rightDiagonalActionFormula hg'.2 e he d
  have hs : PI.FJMP.sw e (fun a => ((a, d) : Ln p q r s)) (fun a => linePos ((a, d) : Ln p q r s))
      = PI.FJM.wt2 e d := rfl
  rw [hs] at hsw
  have hq : (PI.FJM.wt2 e d : ℚ) ≤ 0 := by exact_mod_cast hsw
  rw [hw] at hq
  exact hq
end PositivityTheory.KReal
