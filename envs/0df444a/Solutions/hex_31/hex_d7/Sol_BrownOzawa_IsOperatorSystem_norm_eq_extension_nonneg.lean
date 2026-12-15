-- Prove2me | solution 1 for BrownOzawa.IsOperatorSystem.norm_eq_extension_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T08:02:46.647774+00:00
-- url     : https://prove2.me/submissions/c0770021-d706-4da0-9c26-b80f2a9bfeea

import Definitions.hex_48.hex_5c.Def_BrownOzawa_OperatorSystem
import Theorems.hex_5d.hex_72.Thm_BrownOzawa_IsOperatorSystem_norm_eq_map_one
import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Mathlib

/-!
# Positive maps on operator systems (Brown–Ozawa, Lemma 1.5.15 and Corollary 1.5.16)

An *operator subsystem* of a unital C⋆-algebra `A` is a self-adjoint subspace `E ⊆ A` containing
the unit.

* `BrownOzawa.IsOperatorSystem.norm_eq_map_one` (**Lemma 1.5.15**): a positive linear functional
  `ψ : E → ℂ` has `‖ψ‖ = ψ(1)`, and `norm_eq_extension_nonneg`: any norm-preserving extension
  of `ψ` to `A` is positive.
* `BrownOzawa.IsOperatorSystem.exists_positive_extension` (Krein's extension theorem): every
  positive functional on `E` extends to a positive functional on `A`.
* `BrownOzawa.IsOperatorSystem.exists_cp_extension` (**Corollary 1.5.16**): every completely
  positive map `φ : E → Mₙ(ℂ)` extends to a completely positive map `A → Mₙ(ℂ)`.

The proofs follow the book. For 1.5.15: a positive functional takes real values on self-adjoint
elements (`h = ‖h‖ 1 - (‖h‖ 1 - h)`), hence satisfies `ψ(x⋆) = conj ψ(x)`; after rotating `x`
by a unimodular scalar, `|ψ(x)| = ψ((x + x⋆)/2) ≤ ψ(1) ‖x‖`. For 1.5.16: `φ̂` is positive on the
operator system `Mₙ(E) ⊆ Mₙ(A)`, extends by Krein's theorem to a positive functional `F` on
`Mₙ(A)`, and `F = ψ̂` for the map `ψ(a)ᵢⱼ = F(a eᵢⱼ)`, which is completely positive by
Proposition 1.5.14.
-/

open scoped ComplexOrder CStarAlgebra MatrixOrder
open Complex

noncomputable section

namespace BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]



namespace IsOperatorSystem

variable {E : Submodule ℂ A} (hE : IsOperatorSystem E)








section

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ











end

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_one_le : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · simp [Subsingleton.elim (1 : A) 0]
  · rw [CStarRing.norm_one]

omit [PartialOrder A] [StarOrderedRing A] in
/-- For self-adjoint `h` and real `t`, `‖h + i t 1‖² ≤ ‖h‖² + t²`. -/
lemma norm_add_I_smul_one_sq_le {h : A} (hh : IsSelfAdjoint h) (t : ℝ) :
    ‖h + algebraMap ℂ A ((t : ℂ) * I)‖ ^ 2 ≤ ‖h‖ ^ 2 + t ^ 2 := by
  set c : ℂ := (t : ℂ) * I with hc
  have hconj : star c = -c := by simp [hc]
  have e1 : star (h + algebraMap ℂ A c) = h - algebraMap ℂ A c := by
    rw [star_add, hh.star_eq, ← algebraMap_star_comm, hconj, map_neg, sub_eq_add_neg]
  have e2 : algebraMap ℂ A c * h = h * algebraMap ℂ A c := Algebra.commutes c h
  have hcc : c * c = -((t ^ 2 : ℝ) : ℂ) := by
    rw [hc]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have e3 : star (h + algebraMap ℂ A c) * (h + algebraMap ℂ A c) =
      h * h + algebraMap ℂ A ((t ^ 2 : ℝ) : ℂ) := by
    rw [e1, sub_mul, mul_add, mul_add, e2, ← map_mul, hcc, map_neg]
    abel
  have hn : ‖h + algebraMap ℂ A c‖ ^ 2 = ‖h * h + algebraMap ℂ A ((t ^ 2 : ℝ) : ℂ)‖ := by
    rw [← e3, CStarRing.norm_star_mul_self, sq]
  rw [hn]
  calc ‖h * h + algebraMap ℂ A ((t ^ 2 : ℝ) : ℂ)‖
      ≤ ‖h * h‖ + ‖algebraMap ℂ A ((t ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖h‖ ^ 2 + t ^ 2 := by
        gcongr
        · rw [sq]; exact norm_mul_le _ _
        · rw [Algebra.algebraMap_eq_smul_one]
          refine (norm_smul_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
          calc t ^ 2 * ‖(1 : A)‖ ≤ t ^ 2 * 1 := by gcongr; exact norm_one_le
            _ = t ^ 2 := mul_one _

/-- A continuous functional `g` on a unital C⋆-algebra with `‖g‖ = g(1)` is positive. (Mathlib
has this as `ContinuousLinearMap.monotone_iff_opNorm_eq_map_one` in later versions.) -/
lemma nonneg_of_norm_eq_map_one (g : A →L[ℂ] ℂ) (hg : (‖g‖ : ℂ) = g 1) {a : A} (ha : 0 ≤ a) :
    0 ≤ g a := by
  set N := ‖g‖ with hNdef
  have hN0 : 0 ≤ N := norm_nonneg _
  have him : ∀ h : A, IsSelfAdjoint h → (g h).im = 0 := by
    intro h hh
    set c := g h with hcdef
    have key : ∀ t : ℝ, c.re ^ 2 + (c.im + t * N) ^ 2 ≤ N ^ 2 * (‖h‖ ^ 2 + t ^ 2) := by
      intro t
      have h1 : g (h + algebraMap ℂ A ((t : ℂ) * I)) = c + ((t * N : ℝ) : ℂ) * I := by
        rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul, ← hg, smul_eq_mul]
        push_cast; ring
      have h2 := g.le_opNorm (h + algebraMap ℂ A ((t : ℂ) * I))
      rw [h1] at h2
      have h3 : ‖c + ((t * N : ℝ) : ℂ) * I‖ ^ 2 = c.re ^ 2 + (c.im + t * N) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im]
        ring
      calc c.re ^ 2 + (c.im + t * N) ^ 2 = ‖c + ((t * N : ℝ) : ℂ) * I‖ ^ 2 := h3.symm
        _ ≤ (N * ‖h + algebraMap ℂ A ((t : ℂ) * I)‖) ^ 2 := by gcongr
        _ = N ^ 2 * ‖h + algebraMap ℂ A ((t : ℂ) * I)‖ ^ 2 := by ring
        _ ≤ N ^ 2 * (‖h‖ ^ 2 + t ^ 2) := by gcongr; exact norm_add_I_smul_one_sq_le hh t
    by_contra hne
    rcases hN0.eq_or_lt with hN | hN
    · have := key 0
      rw [← hN] at this
      have : c.im ^ 2 ≤ 0 := by nlinarith [sq_nonneg c.re]
      exact hne (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))
    · set t := (N ^ 2 * ‖h‖ ^ 2 + 1) / (2 * N * c.im) with ht
      have hden : 2 * N * c.im ≠ 0 := by positivity
      have htm : t * (2 * N * c.im) = N ^ 2 * ‖h‖ ^ 2 + 1 := div_mul_cancel₀ _ hden
      have := key t
      nlinarith [sq_nonneg c.re, sq_nonneg c.im]
  have hsa : IsSelfAdjoint a := ha.isSelfAdjoint
  set b : A := algebraMap ℝ A ‖a‖ - a with hb
  have hb0 : 0 ≤ b := sub_nonneg.mpr hsa.le_algebraMap_norm_self
  have hble : b ≤ algebraMap ℝ A ‖a‖ := sub_le_self _ ha
  have hbn : ‖b‖ ≤ ‖a‖ := by
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le hb0 hble).trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (norm_nonneg a)]
    calc ‖a‖ * ‖(1 : A)‖ ≤ ‖a‖ * 1 := by gcongr; exact norm_one_le
      _ = ‖a‖ := mul_one _
  have hgb : g b = (‖a‖ : ℂ) * N - g a := by
    rw [hb, map_sub, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, ← hg,
      smul_eq_mul]
  have hre : ((‖a‖ : ℂ) * N - g a).re ≤ N * ‖a‖ := by
    rw [← hgb]
    calc (g b).re ≤ ‖g b‖ := Complex.re_le_norm _
      _ ≤ N * ‖b‖ := g.le_opNorm b
      _ ≤ N * ‖a‖ := by gcongr
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hre
  rw [Complex.le_def]
  refine ⟨by simp only [zero_re]; nlinarith, by simp [him a hsa]⟩

end IsOperatorSystem
end BrownOzawa
end

/-!
# Positive maps on operator systems (Brown–Ozawa, Lemma 1.5.15 and Corollary 1.5.16)

An *operator subsystem* of a unital C⋆-algebra `A` is a self-adjoint subspace `E ⊆ A` containing
the unit.

* `BrownOzawa.IsOperatorSystem.norm_eq_map_one` (**Lemma 1.5.15**): a positive linear functional
  `ψ : E → ℂ` has `‖ψ‖ = ψ(1)`, and `norm_eq_extension_nonneg`: any norm-preserving extension
  of `ψ` to `A` is positive.
* `BrownOzawa.IsOperatorSystem.exists_positive_extension` (Krein's extension theorem): every
  positive functional on `E` extends to a positive functional on `A`.
* `BrownOzawa.IsOperatorSystem.exists_cp_extension` (**Corollary 1.5.16**): every completely
  positive map `φ : E → Mₙ(ℂ)` extends to a completely positive map `A → Mₙ(ℂ)`.

The proofs follow the book. For 1.5.15: a positive functional takes real values on self-adjoint
elements (`h = ‖h‖ 1 - (‖h‖ 1 - h)`), hence satisfies `ψ(x⋆) = conj ψ(x)`; after rotating `x`
by a unimodular scalar, `|ψ(x)| = ψ((x + x⋆)/2) ≤ ψ(1) ‖x‖`. For 1.5.16: `φ̂` is positive on the
operator system `Mₙ(E) ⊆ Mₙ(A)`, extends by Krein's theorem to a positive functional `F` on
`Mₙ(A)`, and `F = ψ̂` for the map `ψ(a)ᵢⱼ = F(a eᵢⱼ)`, which is completely positive by
Proposition 1.5.14.
-/

open scoped ComplexOrder CStarAlgebra MatrixOrder
open Complex

noncomputable section

section
open BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section
open BrownOzawa.IsOperatorSystem

variable {E : Submodule ℂ A} (hE : IsOperatorSystem E)

section

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ

end
include hE
theorem solution (ψ : E →L[ℂ] ℂ) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
    (g : A →L[ℂ] ℂ) (hg : ∀ x : E, g x = ψ x) (hn : ‖g‖ = ‖ψ‖) {a : A} (ha : 0 ≤ a) :
    0 ≤ g a := by
  refine nonneg_of_norm_eq_map_one g ?_ ha
  rw [hn, norm_eq_map_one hE ψ hψ, ← hg]
  rfl
