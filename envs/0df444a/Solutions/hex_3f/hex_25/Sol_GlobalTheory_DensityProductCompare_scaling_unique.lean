-- Prove2me | solution 1 for GlobalTheory.DensityProductCompare.scaling_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:38:23.258598+00:00
-- url     : https://prove2.me/submissions/9a903c4c-e625-4a97-8aa8-0bd7a4d39fc6

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
import Theorems.hex_08.hex_f5.Thm_GlobalTheory_DensityProductCompare_mult_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DensityProductCompare
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DensityProductCompare
theorem _root_.solution (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (ψ : AddChar (AF F) ℂ) (a b : F) (ha : IndefiniteRowSideFullHecke.LocalDualIndex.IsScalingInf F ψ a)
    (hb : IndefiniteRowSideFullHecke.LocalDualIndex.IsScalingInf F ψ b) : a = b := by
  by_contra hab
  have hc : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hn : (0 : ℝ) < Fintype.card (InfinitePlace F) := by exact_mod_cast Fintype.card_pos
  set n : ℕ := Fintype.card (InfinitePlace F) with hndef
  set y : F := (a - b)⁻¹ * ((2 * n : ℕ) : F)⁻¹ with hy
  have h := (ha (algebraMap F (Ainf F) y)).symm.trans (hb (algebraMap F (Ainf F) y))
  rw [← map_mul, ← map_mul] at h
  have hay : a * y = b * y + ((2 * n : ℕ) : F)⁻¹ := by
    rw [hy]; field_simp; ring
  have htr : ∀ z : F, IndefiniteRowSideFullHecke.LocalDualIndex.traceInf F (algebraMap F (Ainf F) (z + ((2 * n : ℕ) : F)⁻¹)) =
      IndefiniteRowSideFullHecke.LocalDualIndex.traceInf F (algebraMap F (Ainf F) z) + 1 / 2 := by
    intro z
    unfold IndefiniteRowSideFullHecke.LocalDualIndex.traceInf
    have : ∀ w : InfinitePlace F, (w.mult : ℝ) * (InfinitePlace.Completion.extensionEmbedding w
        (algebraMap F (Ainf F) (z + ((2 * n : ℕ) : F)⁻¹) w)).re =
        (w.mult : ℝ) * (InfinitePlace.Completion.extensionEmbedding w
        (algebraMap F (Ainf F) z w)).re + ((2 * n : ℕ) : ℝ)⁻¹ := by
      intro w
      have e : ∀ u : F, algebraMap F (Ainf F) u w = algebraMap F w.Completion u := fun u => rfl
      rw [mult_eq_one, e, e, map_add, map_add, map_inv₀, map_natCast, map_inv₀, map_natCast,
        Complex.add_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      simp
    rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ← hndef, nsmul_eq_mul]
    congr 1
    push_cast
    field_simp
  unfold IndefiniteRowSideFullHecke.LocalDualIndex.stdInf at h
  rw [hay, htr] at h
  rw [Complex.ofReal_add, mul_add, Complex.exp_add] at h
  have h2 : Complex.exp (-(2 * Real.pi * Complex.I) * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    push_cast
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (1 / 2) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [h2] at h
  have h3 := Complex.exp_ne_zero (-(2 * Real.pi * Complex.I) *
    (IndefiniteRowSideFullHecke.LocalDualIndex.traceInf F (algebraMap F (Ainf F) (b * y)) : ℂ))
  apply h3
  linear_combination (-1 / 2 : ℂ) * h
end GlobalTheory.DensityProductCompare
