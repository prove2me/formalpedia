-- Prove2me | solution 2 for GlobalTheory.BlockPoint.alt_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:07:53.151484+00:00
-- url     : https://prove2.me/submissions/f712729a-4d3b-446c-b4c2-8821fb0cc272

import Mathlib
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
import Definitions.hex_21.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBase
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormulaStatement
import Definitions.hex_49.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSymmetricImpliesSwapFlag
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithCalcSwapRegularStatement
import Definitions.hex_2c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentityStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegreeStatement
import Definitions.hex_fd.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneousStatement
import Definitions.hex_26.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPderivDifferenceStatement
import Definitions.hex_31.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricShiftOfIsometric
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPermApplyZero
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.BlockPoint
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.BlockPoint
theorem _root_.solution {n : ℕ} (ψ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (h : ∀ i i' : Fin (n + 1), (i' : ℕ) = i + 1 → ∀ P, ψ (rename (Equiv.swap i i') P) = -ψ P)
    (σ : Equiv.Perm (Fin (n + 1))) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    ψ (rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P := by
  have hswap_lt : ∀ d : ℕ, ∀ i j : Fin (n + 1), (j : ℕ) = (i : ℕ) + d + 1 →
      ∀ Q, ψ (MvPolynomial.rename (Equiv.swap i j) Q) = -ψ Q := by
    intro d
    induction d with
    | zero =>
      intro i j hij Q
      exact h i j (by omega) Q
    | succ d ih =>
      intro i j hij Q
      have hm_ex : ∃ m : Fin (n + 1), (j : ℕ) = (m : ℕ) + 1 ∧ (m : ℕ) = (i : ℕ) + d + 1 :=
        ⟨⟨(j : ℕ) - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
      obtain ⟨m, hmj, him⟩ := hm_ex
      have hne_im : i ≠ m := fun e => by have := congrArg Fin.val e; omega
      have hne_mj : m ≠ j := fun e => by have := congrArg Fin.val e; omega
      have hne_ij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
      have hcomp : Equiv.swap i j = Equiv.swap m j * Equiv.swap i m * Equiv.swap m j := by
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hxi : x = i
        · subst hxi
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_im hne_ij,
              Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hxj : x = j
          · subst hxj
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_im hne_ij]
          · by_cases hxm : x = m
            · subst hxm
              rw [Equiv.swap_apply_of_ne_of_ne hne_im.symm hne_mj, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hne_ij.symm hne_mj.symm, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj,
                  Equiv.swap_apply_of_ne_of_ne hxm hxj,
                  Equiv.swap_apply_of_ne_of_ne hxi hxm,
                  Equiv.swap_apply_of_ne_of_ne hxm hxj]
      have hren : MvPolynomial.rename (Equiv.swap i j) Q =
          MvPolynomial.rename (Equiv.swap m j)
            (MvPolynomial.rename (Equiv.swap i m) (MvPolynomial.rename (Equiv.swap m j) Q)) := by
        rw [hcomp]
        simp only [← MvPolynomial.rename_rename, Equiv.Perm.coe_mul]
      rw [hren, h m j hmj, ih i m him, h m j hmj]
      ring
  have hswap : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ Q, ψ (MvPolynomial.rename (Equiv.swap i j) Q) = -ψ Q := by
    intro i j hij Q
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hswap_lt ((j : ℕ) - (i : ℕ) - 1) i j (by omega) Q
    · rw [Equiv.swap_comm]
      exact hswap_lt ((i : ℕ) - (j : ℕ) - 1) j i (by omega) Q
  revert P
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    intro P
    simp
  | swap_mul f x y hxy ih =>
    intro P
    have hren : MvPolynomial.rename (Equiv.swap x y * f) P =
        MvPolynomial.rename (Equiv.swap x y) (MvPolynomial.rename f P) := by
      rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename]
    rw [hren, hswap x y hxy, ih P, map_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    ring
