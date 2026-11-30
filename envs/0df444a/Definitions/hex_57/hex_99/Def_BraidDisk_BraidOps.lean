-- Prove2me | Definitions.hex_57.hex_99.Def_BraidDisk_BraidOps
-- name    : BraidDisk_BraidOps
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T02:00:47.009232+00:00
-- url     : https://prove2.me/theorems/57998ebc-3fc2-4c4e-9c64-629b167145b7
-- title:
--   Stacking product, inverses, and the group law on $B_n$
-- statement:
--   The **product** of two geometric $n$-braids $eta_1, \beta_2$ is their stacking: the bottom face of $\beta_1$ is glued to the top face of $\beta_2$ and the height is rescaled (the source's Definição 2.3.1, concatenação). In the faithful-projection encoding the gluing is implemented by interpolating between the bottom of $\beta_1$ and the top of $\beta_2$ while reparametrizing the height; the tent map $z \mapsto 2\min(z, 1-z)$, which vanishes at both faces, supplies the reparametrization. The **trivial braid** is the $n$-tuple of vertical strands, and the **inverse** $\bar\beta$ reverses the height coordinate.
--
--   The file proves that these operations respect isotopy — $\beta_1 \sim \beta_1'$ and $\beta_2 \sim \beta_2'$ imply $\beta_1\beta_2 \sim \beta_1'\beta_2'$ (Proposição 2.3.2) — and that on the quotient $B_n$ they satisfy the group axioms, with the tent-map reparametrizations doing the work at both gluing faces: Proposições 2.3.3 (identity), 2.3.4 (inverses), 2.3.5 (associativity), and Teorema 2.3.6, which is recorded as the `Group (BraidGroup n)` instance.
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.3, Definição 2.3.1, Proposições 2.3.2–2.3.5, Teorema 2.3.6, pp. 46–49

import Mathlib
import Definitions.hex_35.hex_92.Def_BraidDisk_BraidGroup

/-!
# Operations on geometric braids: trivial braid, concatenation, inverse

This file formalizes the group operations on geometric $n$-braids of the source
(Amorim, UFAL 2023): Definição 2.3.1 (the product), Proposições 2.3.2-2.3.5 and
Teorema 2.3.6 ($B_n$ is a group).

Concatenation `concat β γ` places `β` in the lower half of the cube (via the
clipped doubling `isoDouble`) and `γ` in the upper half (via `isoDoubleSub`),
realizing the source's stacked-cubes picture of the product.  The inverse
`braidInv β` reverses each strand (`unitInterval.symm`) and reverses the order
of the strands (`β.π.symm`).

The inverse law `β · β⁻¹ ~ 1` (Proposição 2.3.5) is proved by the "tent map"
straightening: the concatenated strand of `concat β (braidInv β)` visits the
point of strand `i` of `β` at height `tent z`, which vanishes at both ends of
the cube, so the family `z ↦ β_i((1-t)·tent z)` deforms the product into the
trivial braid through geometric braids.
-/

namespace BraidDisk

open scoped unitInterval
open Set

/-! ### Coercion lemmas for the unit interval -/

@[simp] theorem val_zero_I : (((0 : I) : I) : ℝ) = 0 := rfl

@[simp] theorem val_one_I : (((1 : I) : I) : ℝ) = 1 := rfl

/-! ### The anchor map -/

theorem anchor_inj (n : ℕ) : Function.Injective (anchor n) := by
  intro i j h
  have hsnd : (anchor n i).2 = (anchor n j).2 := congrArg Prod.snd h
  have hsnd' : (((i : ℕ) : ℝ) + 1) / (((n : ℕ) : ℝ) + 1)
      = (((j : ℕ) : ℝ) + 1) / (((n : ℕ) : ℝ) + 1) := hsnd
  have hn : (((n : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hn hn] at hsnd'
  have hcast : (((i : ℕ) : ℝ) + 1) = (((j : ℕ) : ℝ) + 1) := mul_right_cancel₀ hn hsnd'
  have hrr : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hrr)

/-! ### The trivial braid -/

/-- The trivial geometric $n$-braid: every strand stays at its anchor point
(the identity element of section 2.3 of the source). -/
noncomputable def trivialBraid (n : ℕ) : GeoBraid n where
  toBraidData := ⟨fun j _ => anchor n j, Equiv.refl (Fin n)⟩
  cond :=
    ⟨fun j => rfl, fun j => rfl, fun j => continuous_const,
      fun j _ => by show ((anchor n j).1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num [anchor],
      fun _ i j h hc => h (anchor_inj n hc)⟩

@[simp] theorem trivialBraid_strand (n : ℕ) (j : Fin n) (z : I) :
    (trivialBraid n).strand j z = anchor n j := rfl

@[simp] theorem trivialBraid_π (n : ℕ) : (trivialBraid n).π = Equiv.refl (Fin n) := rfl

/-! ### Additional facts about `isoDouble` and `isoDoubleSub` -/

theorem isoDouble_one : isoDouble 1 = 1 := by
  refine Subtype.ext ?_
  show min ((2 : ℝ) * ((1 : I) : ℝ)) 1 = (1 : ℝ)
  norm_num

theorem isoDoubleSub_zero : isoDoubleSub 0 = 0 := by
  refine Subtype.ext ?_
  show max ((2 : ℝ) * ((0 : I) : ℝ) - 1) 0 = (0 : ℝ)
  norm_num

theorem isoDouble_one_of_ge (z : I) (h : (1 : ℝ) / 2 ≤ (z : ℝ)) : isoDouble z = 1 := by
  refine Subtype.ext ?_
  show min ((2 : ℝ) * (z : ℝ)) 1 = (1 : ℝ)
  exact min_eq_right (show (1 : ℝ) ≤ 2 * (z : ℝ) by linarith)

theorem isoDoubleSub_zero_of_le (z : I) (h : (z : ℝ) ≤ 1 / 2) : isoDoubleSub z = 0 := by
  refine Subtype.ext ?_
  show max ((2 : ℝ) * (z : ℝ) - 1) 0 = (0 : ℝ)
  exact max_eq_right (show (2 : ℝ) * (z : ℝ) - 1 ≤ 0 by linarith)

theorem isoDouble_val (z : I) : ((isoDouble z : I) : ℝ) = min ((2 : ℝ) * (z : ℝ)) 1 := rfl

theorem isoDoubleSub_val (z : I) :
    ((isoDoubleSub z : I) : ℝ) = max ((2 : ℝ) * (z : ℝ) - 1) 0 := rfl

/-! ### Concatenation of geometric braids -/

/-- The product of geometric $n$-braids (Definição 2.3.1): `β` occupies the
lower half of the cube (compressed by `isoDouble`) and `γ` the upper half
(stretched by `isoDoubleSub`), so that strand `j` of the product runs from
$A_j$ through $B_{\beta.\pi(j)} = A_{\beta.\pi(j)}$ at midheight down to
$B_{\gamma.\pi(\beta.\pi(j))}$. -/
noncomputable def concat {n : ℕ} (β γ : GeoBraid n) : GeoBraid n where
  toBraidData :=
    ⟨fun j z => if (z : ℝ) ≤ 1 / 2 then β.strand j (isoDouble z)
      else γ.strand (β.π j) (isoDoubleSub z), β.π.trans γ.π⟩
  cond := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      show (if ((0 : I) : ℝ) ≤ 1 / 2 then β.strand j (isoDouble 0)
        else γ.strand (β.π j) (isoDoubleSub 0)) = anchor n j
      simp only [if_pos (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2), isoDouble_zero]
      exact β.cond.1 j
    · intro j
      show (if ((1 : I) : ℝ) ≤ 1 / 2 then β.strand j (isoDouble 1)
        else γ.strand (β.π j) (isoDoubleSub 1)) = anchor n ((β.π.trans γ.π) j)
      simp only [if_neg (by norm_num : ¬(((1 : I) : ℝ) ≤ 1 / 2)), isoDoubleSub_one]
      exact γ.cond.2.1 (β.π j)
    · intro j
      refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
      · exact (β.cond.2.2.1 j).comp isoDouble_continuous
      · exact (γ.cond.2.2.1 (β.π j)).comp isoDoubleSub_continuous
      · intro z hz
        have e1 : isoDouble z = 1 :=
          Subtype.ext (min_eq_right (show (1 : ℝ) ≤ 2 * (z : ℝ) by linarith))
        have e2 : isoDoubleSub z = 0 :=
          Subtype.ext (max_eq_right (show (2 : ℝ) * (z : ℝ) - 1 ≤ 0 by linarith))
        show β.toBraidData.strand j (isoDouble z)
          = γ.toBraidData.strand (β.π j) (isoDoubleSub z)
        rw [e1, e2, β.cond.2.1 j]
        exact (γ.cond.1 (β.π j)).symm
    · intro j z
      by_cases h : (z : ℝ) ≤ 1 / 2
      · simp only [if_pos h]
        exact β.cond.2.2.2.1 j (isoDouble z)
      · simp only [if_neg h]
        exact γ.cond.2.2.2.1 (β.π j) (isoDoubleSub z)
    · intro t i j hij
      by_cases h : (t : ℝ) ≤ 1 / 2
      · simp only [if_pos h]
        exact β.cond.2.2.2.2 (isoDouble t) i j hij
      · simp only [if_neg h]
        refine γ.cond.2.2.2.2 (isoDoubleSub t) (β.π i) (β.π j) ?_
        exact fun hc => hij (Equiv.injective β.π hc)

@[simp] theorem concat_strand {n : ℕ} (β γ : GeoBraid n) (j : Fin n) (z : I) :
    (concat β γ).strand j z =
      if (z : ℝ) ≤ 1 / 2 then β.strand j (isoDouble z)
      else γ.strand (β.π j) (isoDoubleSub z) := rfl

@[simp] theorem concat_π {n : ℕ} (β γ : GeoBraid n) :
    (concat β γ).π = β.π.trans γ.π := rfl

/-! ### The inverse of a geometric braid -/

/-- The inverse geometric braid: strand `j` of `braidInv β` is strand
$\pi_\beta^{-1}(j)$ of `β` traversed with reversed height, so the product
runs through the picture of `β` backwards (Definição 2.3.5 of the source,
$\bar\beta$). -/
noncomputable def braidInv {n : ℕ} (β : GeoBraid n) : GeoBraid n where
  toBraidData := ⟨fun j z => β.strand (β.π.symm j) (unitInterval.symm z), β.π.symm⟩
  cond := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      show β.toBraidData.strand (β.π.symm j) (unitInterval.symm 0) = anchor n j
      rw [unitInterval.symm_zero, β.cond.2.1]
      exact congrArg (anchor n) (Equiv.apply_symm_apply β.π j)
    · intro j
      show β.toBraidData.strand (β.π.symm j) (unitInterval.symm 1) = anchor n (β.π.symm j)
      rw [unitInterval.symm_one, β.cond.1]
    · intro j
      exact (β.cond.2.2.1 (β.π.symm j)).comp unitInterval.continuous_symm
    · intro j z
      exact β.cond.2.2.2.1 (β.π.symm j) (unitInterval.symm z)
    · intro t i j hij
      refine β.cond.2.2.2.2 (unitInterval.symm t) (β.π.symm i) (β.π.symm j) ?_
      exact fun hc => hij (Equiv.injective β.π.symm hc)

@[simp] theorem braidInv_strand {n : ℕ} (β : GeoBraid n) (j : Fin n) (z : I) :
    (braidInv β).strand j z = β.strand (β.π.symm j) (unitInterval.symm z) := rfl

@[simp] theorem braidInv_π {n : ℕ} (β : GeoBraid n) : (braidInv β).π = β.π.symm := rfl

/-! ### The tent map -/

theorem tent_val_mem (z : I) :
    (2 : ℝ) * min ((z : I) : ℝ) (1 - (z : I) : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hl : (0 : ℝ) ≤ min ((z : I) : ℝ) (1 - (z : I) : ℝ) :=
    le_min z.2.1 (by linarith [z.2.2])
  have h1 : min ((z : I) : ℝ) (1 - ((z : I) : ℝ)) ≤ ((z : I) : ℝ) := min_le_left _ _
  have h2 : min ((z : I) : ℝ) (1 - ((z : I) : ℝ)) ≤ 1 - ((z : I) : ℝ) := min_le_right _ _
  have hsum := add_le_add h1 h2
  exact ⟨mul_nonneg (by norm_num) hl, by linarith⟩

/-- The tent map $z \mapsto 2\min(z, 1-z)$: it vanishes at both ends of the
unit interval and peaks at $1$ in the middle. -/
noncomputable def tent (z : I) : I :=
  ⟨(2 : ℝ) * min ((z : I) : ℝ) (1 - (z : I) : ℝ), tent_val_mem z⟩

theorem tent_mem (z : I) : ((tent z : I) : ℝ) ∈ Icc (0 : ℝ) 1 := tent_val_mem z

theorem tent_continuous : Continuous tent :=
  Continuous.subtype_mk
    (continuous_const.mul
      (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)))
    tent_val_mem

theorem tent_val_le (z : I) (h : (z : ℝ) ≤ 1 / 2) :
    ((tent z : I) : ℝ) = (2 : ℝ) * z := by
  show (2 : ℝ) * min ((z : I) : ℝ) (1 - (z : I) : ℝ) = 2 * (z : ℝ)
  rw [min_eq_left (show (z : ℝ) ≤ 1 - (z : ℝ) by linarith)]

theorem tent_val_ge (z : I) (h : (1 : ℝ) / 2 ≤ (z : ℝ)) :
    ((tent z : I) : ℝ) = (2 : ℝ) - (2 : ℝ) * z := by
  show (2 : ℝ) * min ((z : I) : ℝ) (1 - (z : I) : ℝ) = 2 - 2 * (z : ℝ)
  rw [min_eq_right (show 1 - (z : ℝ) ≤ (z : ℝ) by linarith)]
  ring

theorem tent_zero : tent 0 = 0 := by
  refine Subtype.ext ?_
  show (2 : ℝ) * min (((0 : I) : I) : ℝ) (1 - ((0 : I) : I) : ℝ) = (0 : ℝ)
  norm_num

theorem tent_one : tent 1 = 0 := by
  refine Subtype.ext ?_
  show (2 : ℝ) * min (((1 : I) : I) : ℝ) (1 - ((1 : I) : I) : ℝ) = (0 : ℝ)
  norm_num

theorem tent_zero_case (z : I) (h : ((tent z : I) : ℝ) = 0) :
    (z : ℝ) = 0 ∨ (z : ℝ) = 1 := by
  rw [show ((tent z : I) : ℝ) = (2 : ℝ) * min ((z : I) : ℝ) (1 - ((z : I) : ℝ)) from rfl,
    mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (by norm_num)
  · rcases le_total ((z : I) : ℝ) (1 - ((z : I) : ℝ)) with hl | hg
    · rw [min_eq_left hl] at h
      left
      linarith
    · rw [min_eq_right hg] at h
      right
      linarith

theorem symm_val (z : I) : (((unitInterval.symm z : I) : I) : ℝ) = 1 - (z : I) := rfl

theorem tent_eq_isoDouble (z : I) (h : (z : ℝ) ≤ 1 / 2) : tent z = isoDouble z := by
  refine Subtype.ext ?_
  show (2 : ℝ) * min ((z : I) : ℝ) (1 - ((z : I) : ℝ)) = min ((2 : ℝ) * (z : ℝ)) 1
  rw [min_eq_left (show (z : ℝ) ≤ 1 - ((z : I) : ℝ) by linarith)]
  exact (min_eq_left (show (2 : ℝ) * (z : ℝ) ≤ 1 by linarith)).symm

theorem symm_isoDoubleSub_eq_tent (z : I) (h : (1 : ℝ) / 2 ≤ (z : ℝ)) :
    unitInterval.symm (isoDoubleSub z) = tent z := by
  refine Subtype.ext ?_
  show (1 : ℝ) - max ((2 : ℝ) * (z : ℝ) - 1) 0
    = (2 : ℝ) * min ((z : I) : ℝ) (1 - ((z : I) : ℝ))
  rw [max_eq_left (show (0 : ℝ) ≤ (2 : ℝ) * (z : ℝ) - 1 by linarith),
    min_eq_right (show 1 - ((z : I) : ℝ) ≤ ((z : I) : ℝ) by linarith)]
  ring

theorem symm_tent_eq_isoDoubleSub (z : I) (h : (1 : ℝ) / 2 ≤ (z : ℝ)) :
    unitInterval.symm (tent z) = isoDoubleSub z := by
  refine Subtype.ext ?_
  show (1 : ℝ) - (2 : ℝ) * min ((z : I) : ℝ) (1 - ((z : I) : ℝ))
    = max ((2 : ℝ) * (z : ℝ) - 1) 0
  rw [min_eq_right (show 1 - ((z : I) : ℝ) ≤ ((z : I) : ℝ) by linarith),
    max_eq_left (show (0 : ℝ) ≤ (2 : ℝ) * (z : ℝ) - 1 by linarith)]
  ring

/-! ### Warps for the inverse law -/

theorem invWarp_val_mem (t z : I) :
    (1 - (t : ℝ)) * ((tent z : I) : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have h1 : (1 : ℝ) - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  have h2 : (0 : ℝ) ≤ ((tent z : I) : ℝ) := tent_mem z |>.1
  have h3 : ((tent z : I) : ℝ) ≤ 1 := tent_mem z |>.2
  have hup : (1 - (t : ℝ)) * ((tent z : I) : ℝ) ≤ (1 - (t : ℝ)) * 1 :=
    mul_le_mul_of_nonneg_left h3 h0
  simp only [mul_one] at hup
  exact ⟨mul_nonneg h0 h2, le_trans hup h1⟩

theorem one_sub_invWarp_val_mem (t z : I) :
    (1 : ℝ) - (1 - (t : ℝ)) * ((tent z : I) : ℝ) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := invWarp_val_mem t z
  exact ⟨by linarith, by linarith⟩

/-- The shrinking warp `z ↦ (1-t)·tent z` used to straighten `β · β⁻¹`. -/
noncomputable def invWarp (t z : I) : I :=
  ⟨(1 - (t : ℝ)) * ((tent z : I) : ℝ), invWarp_val_mem t z⟩

/-- The reflected shrinking warp `z ↦ 1-(1-t)·tent z` used to straighten
`β⁻¹ · β`. -/
noncomputable def invWarp' (t z : I) : I :=
  ⟨(1 : ℝ) - (1 - (t : ℝ)) * ((tent z : I) : ℝ), one_sub_invWarp_val_mem t z⟩

theorem invWarp_continuous :
    Continuous (fun p : I × I => invWarp p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (tent_continuous.comp continuous_snd)))
    (fun p => invWarp_val_mem p.1 p.2)

theorem invWarp_fixed_continuous (t : I) :
    Continuous (fun z : I => invWarp t z) :=
  Continuous.subtype_mk
    (continuous_const.mul (continuous_subtype_val.comp tent_continuous))
    (fun z => invWarp_val_mem t z)

theorem invWarp'_continuous :
    Continuous (fun p : I × I => invWarp' p.1 p.2) :=
  Continuous.subtype_mk
    (continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (tent_continuous.comp continuous_snd))))
    (fun p => one_sub_invWarp_val_mem p.1 p.2)

theorem invWarp'_fixed_continuous (t : I) :
    Continuous (fun z : I => invWarp' t z) :=
  Continuous.subtype_mk
    (continuous_const.sub
      (continuous_const.mul (continuous_subtype_val.comp tent_continuous)))
    (fun z => one_sub_invWarp_val_mem t z)

theorem invWarp_zero (t : I) : invWarp t 0 = 0 := by
  refine Subtype.ext ?_
  show (1 - (t : ℝ)) * ((tent 0 : I) : ℝ) = (0 : ℝ)
  rw [tent_zero]
  norm_num

theorem invWarp_one (t : I) : invWarp t 1 = 0 := by
  refine Subtype.ext ?_
  show (1 - (t : ℝ)) * ((tent 1 : I) : ℝ) = (0 : ℝ)
  rw [tent_one]
  norm_num

theorem invWarp_at_zero (z : I) : invWarp 0 z = tent z := by
  refine Subtype.ext ?_
  show (1 - (0 : ℝ)) * ((tent z : I) : ℝ) = ((tent z : I) : ℝ)
  norm_num

theorem invWarp_at_one (z : I) : invWarp 1 z = 0 := by
  refine Subtype.ext ?_
  show (1 - (1 : ℝ)) * ((tent z : I) : ℝ) = (0 : ℝ)
  norm_num

theorem invWarp'_zero (t : I) : invWarp' t 0 = 1 := by
  refine Subtype.ext ?_
  show (1 : ℝ) - (1 - (t : ℝ)) * ((tent 0 : I) : ℝ) = (1 : ℝ)
  rw [tent_zero]
  norm_num

theorem invWarp'_one (t : I) : invWarp' t 1 = 1 := by
  refine Subtype.ext ?_
  show (1 : ℝ) - (1 - (t : ℝ)) * ((tent 1 : I) : ℝ) = (1 : ℝ)
  rw [tent_one]
  norm_num

theorem invWarp'_at_zero (z : I) : invWarp' 0 z = unitInterval.symm (tent z) := by
  refine Subtype.ext ?_
  show (1 : ℝ) - (1 - (0 : ℝ)) * ((tent z : I) : ℝ)
    = (((unitInterval.symm (tent z) : I) : I) : ℝ)
  rw [symm_val]
  norm_num

theorem invWarp'_at_one (z : I) : invWarp' 1 z = 1 := by
  refine Subtype.ext ?_
  show (1 : ℝ) - (1 - (1 : ℝ)) * ((tent z : I) : ℝ) = (1 : ℝ)
  norm_num

/-! ### Concatenation with an isotopic braid -/

theorem isotopic_symm {n : ℕ} {a b : GeoBraid n} (h : Isotopic a b) : Isotopic b a :=
  (isotopic_equivalence n).symm h

theorem isotopic_trans {n : ℕ} {a b c : GeoBraid n} (h₁ : Isotopic a b) (h₂ : Isotopic b c) :
    Isotopic a c := (isotopic_equivalence n).trans h₁ h₂

theorem isotopic_concat_left {n : ℕ} {β β' : GeoBraid n} (h : Isotopic β β')
    (γ : GeoBraid n) : Isotopic (concat β γ) (concat β' γ) := by
  obtain ⟨hπ, ⟨F, hFc, hFb, hF0, hF1⟩⟩ := h
  refine ⟨by rw [concat_π, concat_π, hπ],
    ⟨⟨fun t j z => if (z : ℝ) ≤ 1 / 2 then F t j (isoDouble z)
      else γ.strand (β.π j) (isoDoubleSub z), ?_, ?_, ?_, ?_⟩⟩⟩
  · intro j
    refine Continuous.if_le ?_ ?_
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact (hFc j).comp
        (continuous_fst.prodMk (isoDouble_continuous.comp continuous_snd))
    · exact (γ.cond.2.2.1 (β.π j)).comp (isoDoubleSub_continuous.comp continuous_snd)
    · intro p hp
      have e1 : isoDouble p.2 = 1 :=
        Subtype.ext (min_eq_right (show (1 : ℝ) ≤ 2 * (p.2 : I) by linarith))
      have e2 : isoDoubleSub p.2 = 0 :=
        Subtype.ext (max_eq_right (show (2 : ℝ) * (p.2 : I) - 1 ≤ 0 by linarith))
      show F p.1 j (isoDouble p.2) = γ.toBraidData.strand (β.π j) (isoDoubleSub p.2)
      rw [e1, e2, hFb p.1 |>.2.1 j]
      exact (γ.cond.1 (β.π j)).symm
  · intro t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      simp only [if_pos (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2), isoDouble_zero]
      exact hFb t |>.1 j
    · intro j
      simp only [if_neg (by norm_num : ¬(((1 : I) : ℝ) ≤ 1 / 2)), isoDoubleSub_one]
      exact γ.cond.2.1 (β.π j)
    · intro j
      refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
      · exact (hFc j).comp (continuous_const.prodMk isoDouble_continuous)
      · exact (γ.cond.2.2.1 (β.π j)).comp isoDoubleSub_continuous
      · intro z hz
        have e1 : isoDouble z = 1 :=
          Subtype.ext (min_eq_right (show (1 : ℝ) ≤ 2 * (z : ℝ) by linarith))
        have e2 : isoDoubleSub z = 0 :=
          Subtype.ext (max_eq_right (show (2 : ℝ) * (z : ℝ) - 1 ≤ 0 by linarith))
        show F t j (isoDouble z) = γ.toBraidData.strand (β.π j) (isoDoubleSub z)
        rw [e1, e2, hFb t |>.2.1 j]
        exact (γ.cond.1 (β.π j)).symm
    · intro j z
      by_cases hz : (z : ℝ) ≤ 1 / 2
      · simp only [if_pos hz]
        exact hFb t |>.2.2.2.1 j (isoDouble z)
      · simp only [if_neg hz]
        exact γ.cond.2.2.2.1 (β.π j) (isoDoubleSub z)
    · intro s i j hij
      by_cases hz : (s : ℝ) ≤ 1 / 2
      · simp only [if_pos hz]
        exact hFb t |>.2.2.2.2 (isoDouble s) i j hij
      · simp only [if_neg hz]
        refine γ.cond.2.2.2.2 (isoDoubleSub s) (β.π i) (β.π j) ?_
        exact fun hc => hij (Equiv.injective β.π hc)
  · intro j z
    rw [concat_strand]
    by_cases hz : (z : ℝ) ≤ 1 / 2
    · simp only [if_pos hz, hF0 j]
    · simp only [if_neg hz]
  · intro j z
    rw [concat_strand]
    by_cases hz : (z : ℝ) ≤ 1 / 2
    · simp only [if_pos hz, hF1 j]
    · simp only [if_neg hz, ← hπ]

theorem isotopic_concat_right {n : ℕ} (β : GeoBraid n) {γ γ' : GeoBraid n}
    (h : Isotopic γ γ') : Isotopic (concat β γ) (concat β γ') := by
  obtain ⟨hπ, ⟨G, hGc, hGb, hG0, hG1⟩⟩ := h
  refine ⟨by rw [concat_π, concat_π, hπ],
    ⟨⟨fun t j z => if (z : ℝ) ≤ 1 / 2 then β.strand j (isoDouble z)
      else G t (β.π j) (isoDoubleSub z), ?_, ?_, ?_, ?_⟩⟩⟩
  · intro j
    refine Continuous.if_le ?_ ?_
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact (β.cond.2.2.1 j).comp (isoDouble_continuous.comp continuous_snd)
    · exact (hGc (β.π j)).comp
        (continuous_fst.prodMk (isoDoubleSub_continuous.comp continuous_snd))
    · intro p hp
      have e1 : isoDouble p.2 = 1 :=
        Subtype.ext (min_eq_right (show (1 : ℝ) ≤ 2 * (p.2 : I) by linarith))
      have e2 : isoDoubleSub p.2 = 0 :=
        Subtype.ext (max_eq_right (show (2 : ℝ) * (p.2 : I) - 1 ≤ 0 by linarith))
      show β.toBraidData.strand j (isoDouble p.2) = G p.1 (β.π j) (isoDoubleSub p.2)
      rw [e1, e2, β.cond.2.1 j]
      exact (hGb p.1 |>.1 (β.π j)).symm
  · intro t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      simp only [if_pos (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2), isoDouble_zero]
      exact β.cond.1 j
    · intro j
      simp only [if_neg (by norm_num : ¬(((1 : I) : ℝ) ≤ 1 / 2)), isoDoubleSub_one]
      exact hGb t |>.2.1 (β.π j)
    · intro j
      refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
      · exact (β.cond.2.2.1 j).comp isoDouble_continuous
      · exact (hGc (β.π j)).comp (continuous_const.prodMk isoDoubleSub_continuous)
      · intro z hz
        have e1 : isoDouble z = 1 :=
          Subtype.ext (min_eq_right (show (1 : ℝ) ≤ 2 * (z : ℝ) by linarith))
        have e2 : isoDoubleSub z = 0 :=
          Subtype.ext (max_eq_right (show (2 : ℝ) * (z : ℝ) - 1 ≤ 0 by linarith))
        show β.toBraidData.strand j (isoDouble z) = G t (β.π j) (isoDoubleSub z)
        rw [e1, e2, β.cond.2.1 j]
        exact (hGb t |>.1 (β.π j)).symm
    · intro j z
      by_cases hz : (z : ℝ) ≤ 1 / 2
      · simp only [if_pos hz]
        exact β.cond.2.2.2.1 j (isoDouble z)
      · simp only [if_neg hz]
        exact hGb t |>.2.2.2.1 (β.π j) (isoDoubleSub z)
    · intro s i j hij
      by_cases hz : (s : ℝ) ≤ 1 / 2
      · simp only [if_pos hz]
        exact β.cond.2.2.2.2 (isoDouble s) i j hij
      · simp only [if_neg hz]
        refine hGb t |>.2.2.2.2 (isoDoubleSub s) (β.π i) (β.π j) ?_
        exact fun hc => hij (Equiv.injective β.π hc)
  · intro j z
    rw [concat_strand]
    by_cases hz : (z : ℝ) ≤ 1 / 2
    · simp only [if_pos hz]
    · simp only [if_neg hz, hG0 (β.π j)]
  · intro j z
    rw [concat_strand]
    by_cases hz : (z : ℝ) ≤ 1 / 2
    · simp only [if_pos hz]
    · simp only [if_neg hz, hG1 (β.π j)]

theorem isotopic_braidInv {n : ℕ} {β β' : GeoBraid n} (h : Isotopic β β') :
    Isotopic (braidInv β) (braidInv β') := by
  obtain ⟨hπ, ⟨F, hFc, hFb, hF0, hF1⟩⟩ := h
  refine ⟨by rw [braidInv_π, braidInv_π, hπ],
    ⟨⟨fun t j z => F t (β.π.symm j) (unitInterval.symm z), ?_, ?_, ?_, ?_⟩⟩⟩
  · intro j
    exact (hFc (β.π.symm j)).comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  · intro t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      show F t (β.π.symm j) (unitInterval.symm 0) = anchor n j
      rw [unitInterval.symm_zero, hFb t |>.2.1 (β.π.symm j), Equiv.apply_symm_apply]
    · intro j
      show F t (β.π.symm j) (unitInterval.symm 1) = anchor n (β.π.symm j)
      rw [unitInterval.symm_one, hFb t |>.1 (β.π.symm j)]
    · intro j
      exact (hFc (β.π.symm j)).comp
        (continuous_const.prodMk unitInterval.continuous_symm)
    · intro j z
      exact hFb t |>.2.2.2.1 (β.π.symm j) (unitInterval.symm z)
    · intro s i j hij
      exact hFb t |>.2.2.2.2 (unitInterval.symm s) (β.π.symm i) (β.π.symm j)
        (fun hc => hij (Equiv.injective β.π.symm hc))
  · intro j z
    exact hF0 (β.π.symm j) (unitInterval.symm z)
  · intro j z
    rw [braidInv_strand, ← hπ]
    exact hF1 (β.π.symm j) (unitInterval.symm z)

/-! ### Reparametrization -/

theorem reparamWarp_val_mem (t z : I) (u : I → I) :
    (1 - (t : ℝ)) * ((z : I) : ℝ) + (t : ℝ) * (((u z : I) : I) : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have h1 : (1 : ℝ) - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  have h2 : (0 : ℝ) ≤ ((z : I) : ℝ) := by linarith [z.2.1]
  have h3 : ((z : I) : ℝ) ≤ 1 := by linarith [z.2.2]
  have h4 : (0 : ℝ) ≤ (((u z : I) : I) : ℝ) := by linarith [(u z).2.1]
  have h5 : (((u z : I) : I) : ℝ) ≤ 1 := by linarith [(u z).2.2]
  constructor
  · have e1 : (0 : ℝ) ≤ (1 - (t : ℝ)) * ((z : I) : ℝ) := mul_nonneg h0 h2
    have e2 : (0 : ℝ) ≤ (t : ℝ) * (((u z : I) : I) : ℝ) :=
      mul_nonneg (by linarith [t.2.2]) h4
    linarith
  · have e1 : (1 - (t : ℝ)) * ((z : I) : ℝ) ≤ (1 - (t : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left h3 h0
    have e2 : (t : ℝ) * (((u z : I) : I) : ℝ) ≤ (t : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h5 t.2.1
    simp only [mul_one] at e1 e2
    linarith

/-- The linear-interpolation warp between the identity and a reparametrizing
map `u`. -/
noncomputable def reparamWarp (t z : I) (u : I → I) : I :=
  ⟨(1 - (t : ℝ)) * ((z : I) : ℝ) + (t : ℝ) * (((u z : I) : I) : ℝ),
    reparamWarp_val_mem t z u⟩

theorem reparamWarp_continuous (u : I → I) (hu : Continuous u) :
    Continuous (fun p : I × I => reparamWarp p.1 p.2 u) :=
  Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (hu.comp continuous_snd))))
    (fun p => reparamWarp_val_mem p.1 p.2 u)

theorem reparamWarp_fixed_continuous (t : I) (u : I → I) (hu : Continuous u) :
    Continuous (fun z : I => reparamWarp t z u) :=
  Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).add
      (continuous_const.mul (continuous_subtype_val.comp hu)))
    (fun z => reparamWarp_val_mem t z u)

theorem reparamWarp_id0 (z : I) (u : I → I) : reparamWarp 0 z u = z := by
  refine Subtype.ext ?_
  show (1 - (0 : ℝ)) * ((z : I) : ℝ) + (0 : ℝ) * (((u z : I) : I) : ℝ) = ((z : I) : ℝ)
  norm_num

theorem reparamWarp_top (z : I) (u : I → I) : reparamWarp 1 z u = u z := by
  refine Subtype.ext ?_
  show (1 - (1 : ℝ)) * ((z : I) : ℝ) + (1 : ℝ) * (((u z : I) : I) : ℝ) = (((u z : I) : I) : ℝ)
  norm_num

theorem reparamWarp_zero (t : I) (u : I → I) (hu0 : u 0 = 0) : reparamWarp t 0 u = 0 := by
  refine Subtype.ext ?_
  show (1 - (t : ℝ)) * (((0 : I) : I) : ℝ) + (t : ℝ) * (((u 0 : I) : I) : ℝ) = (0 : ℝ)
  rw [hu0, val_zero_I]
  norm_num

theorem reparamWarp_oneT (t : I) (u : I → I) (hu1 : u 1 = 1) : reparamWarp t 1 u = 1 := by
  refine Subtype.ext ?_
  show (1 - (t : ℝ)) * (((1 : I) : I) : ℝ) + (t : ℝ) * (((u 1 : I) : I) : ℝ) = (1 : ℝ)
  rw [hu1, val_one_I]
  ring

/-- If `β'` is `β` with every strand reparametrized by a fixed map `u` that
fixes the endpoints of the interval, then `β` and `β'` are isotopic. -/
theorem isotopic_reparam {n : ℕ} (β β' : GeoBraid n) (u : I → I)
    (hu : Continuous u) (hu0 : u 0 = 0) (hu1 : u 1 = 1)
    (hstrand : ∀ (i : Fin n) (z : I), β'.strand i z = β.strand i (u z))
    (hπ : β'.π = β.π) : Isotopic β β' := by
  refine ⟨hπ.symm, ⟨⟨fun t i z => β.strand i (reparamWarp t z u), fun i => ?_,
    fun t => ?_, ?_, ?_⟩⟩⟩
  · exact (β.cond.2.2.1 i).comp (reparamWarp_continuous u hu)
  · refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i z => ?_, fun s i j hij => ?_⟩
    · show β.strand i (reparamWarp t 0 u) = anchor n i
      rw [reparamWarp_zero t u hu0]
      exact β.cond.1 i
    · show β.strand i (reparamWarp t 1 u) = anchor n (β.π i)
      rw [reparamWarp_oneT t u hu1]
      exact β.cond.2.1 i
    · exact (β.cond.2.2.1 i).comp (reparamWarp_fixed_continuous t u hu)
    · exact β.cond.2.2.2.1 i (reparamWarp t z u)
    · exact β.cond.2.2.2.2 (reparamWarp t s u) i j hij
  · intro i z
    show β.strand i (reparamWarp 0 z u) = β.strand i z
    rw [reparamWarp_id0 z u]
  · intro i z
    show β.strand i (reparamWarp 1 z u) = β'.strand i z
    rw [reparamWarp_top z u]
    exact (hstrand i z).symm

/-! ### The identity laws -/

/-- Proposições 2.3.4: `β · 1 ~ β`, by expanding the concatenated braid
(the trivial braid contributes only anchor points, so the composite is `β`
reparametrized by `isoDoubleSub`). -/
theorem one_mul_geo (n : ℕ) (β : GeoBraid n) : Isotopic β (concat (trivialBraid n) β) := by
  refine isotopic_reparam β (concat (trivialBraid n) β) isoDoubleSub isoDoubleSub_continuous
    isoDoubleSub_zero isoDoubleSub_one ?_ ?_
  · intro i z
    rw [concat_strand]
    by_cases h : (z : ℝ) ≤ 1 / 2
    · simp only [if_pos h, trivialBraid_strand, isoDoubleSub_zero_of_le z h]
      exact (β.cond.1 i).symm
    · simp only [if_neg h, trivialBraid_π, Equiv.refl_apply]
  · rw [concat_π, trivialBraid_π]
    exact Equiv.refl_trans β.π

/-- Proposições 2.3.4: `β · 1 ~ β`, by compressing `β` (reparametrization by
`isoDouble`). -/
theorem mul_one_geo (n : ℕ) (β : GeoBraid n) : Isotopic β (concat β (trivialBraid n)) := by
  refine isotopic_reparam β (concat β (trivialBraid n)) isoDouble isoDouble_continuous
    isoDouble_zero isoDouble_one ?_ ?_
  · intro i z
    rw [concat_strand]
    by_cases h : (z : ℝ) ≤ 1 / 2
    · simp only [if_pos h]
    · simp only [if_neg h, trivialBraid_strand, isoDouble_one_of_ge z (by linarith)]
      exact (β.cond.2.1 i).symm
  · rw [concat_π, trivialBraid_π]
    exact Equiv.trans_refl β.π

/-! ### The inverse laws (Proposição 2.3.5) -/

/-- Proposição 2.3.5: `β · β̄ ~ 1`.  The strand of `concat β (braidInv β)` at
height `z` is the strand of `β` at height `tent z`, which vanishes at both
ends, so multiplying the excursion by `1-t` straightens the product. -/
theorem isotopic_mul_inv {n : ℕ} (β : GeoBraid n) :
    Isotopic (concat β (braidInv β)) (trivialBraid n) := by
  have hπ : (concat β (braidInv β)).π = Equiv.refl (Fin n) := by
    rw [concat_π]
    exact Equiv.self_trans_symm β.π
  refine ⟨hπ, ⟨⟨fun t i z => β.strand i (invWarp t z), fun i => ?_, fun t => ?_, ?_, ?_⟩⟩⟩
  · exact (β.cond.2.2.1 i).comp invWarp_continuous
  · refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i z => ?_, fun s i j hij => ?_⟩
    · show β.strand i (invWarp t 0) = anchor n i
      rw [invWarp_zero t]
      exact β.cond.1 i
    · show β.strand i (invWarp t 1) = anchor n ((β.π.trans β.π.symm) i)
      rw [invWarp_one t, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact β.cond.1 i
    · exact (β.cond.2.2.1 i).comp (invWarp_fixed_continuous t)
    · exact β.cond.2.2.2.1 i (invWarp t z)
    · exact β.cond.2.2.2.2 (invWarp t s) i j hij
  · intro i z
    show β.strand i (invWarp 0 z) = (concat β (braidInv β)).strand i z
    rw [concat_strand, invWarp_at_zero]
    by_cases hz : (z : ℝ) ≤ 1 / 2
    · simp only [if_pos hz]
      rw [tent_eq_isoDouble z hz]
    · simp only [if_neg hz, braidInv_strand, Equiv.symm_apply_apply]
      rw [symm_isoDoubleSub_eq_tent z (by linarith)]
  · intro i z
    show β.toBraidData.strand i (invWarp 1 z) = (trivialBraid n).strand i z
    rw [invWarp_at_one, trivialBraid_strand, β.cond.1 i]

/-- Proposição 2.3.5: `β̄ · β ~ 1`, by the reflected tent straightening. -/
theorem isotopic_inv_mul {n : ℕ} (β : GeoBraid n) :
    Isotopic (concat (braidInv β) β) (trivialBraid n) := by
  have hπ : (concat (braidInv β) β).π = Equiv.refl (Fin n) := by
    rw [concat_π]
    exact Equiv.symm_trans_self β.π
  refine ⟨hπ, ⟨⟨fun t j z => β.strand (β.π.symm j) (invWarp' t z), fun j => ?_,
    fun t => ?_, ?_, ?_⟩⟩⟩
  · exact (β.cond.2.2.1 (β.π.symm j)).comp invWarp'_continuous
  · refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j z => ?_, fun s i j hij => ?_⟩
    · show β.toBraidData.strand (β.π.symm j) (invWarp' t 0) = anchor n j
      rw [invWarp'_zero t, β.cond.2.1]
      exact congrArg (anchor n) (Equiv.apply_symm_apply β.π j)
    · show β.toBraidData.strand (β.π.symm j) (invWarp' t 1)
        = anchor n ((β.π.symm.trans β.π) j)
      rw [invWarp'_one t, Equiv.trans_apply, β.cond.2.1]
      rfl
    · exact (β.cond.2.2.1 (β.π.symm j)).comp (invWarp'_fixed_continuous t)
    · exact β.cond.2.2.2.1 (β.π.symm j) (invWarp' t z)
    · refine β.cond.2.2.2.2 (invWarp' t s) (β.π.symm i) (β.π.symm j) ?_
      exact fun hc => hij (Equiv.injective β.π.symm hc)
  · intro j z
    show β.strand (β.π.symm j) (invWarp' 0 z) = (concat (braidInv β) β).strand j z
    rw [concat_strand, invWarp'_at_zero]
    by_cases hz : (z : ℝ) ≤ 1 / 2
    · simp only [if_pos hz, braidInv_strand]
      rw [tent_eq_isoDouble z hz]
    · simp only [if_neg hz, braidInv_strand, braidInv_π]
      rw [symm_tent_eq_isoDoubleSub z (by linarith)]
  · intro j z
    show β.toBraidData.strand (β.π.symm j) (invWarp' 1 z) = (trivialBraid n).strand j z
    rw [invWarp'_at_one, trivialBraid_strand, β.cond.2.1]
    exact congrArg (anchor n) (Equiv.apply_symm_apply β.π j)

/-! ### Associativity -/

theorem half_mem (z : I) : ((z : I) : ℝ) / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [z.2.1], by linarith [z.2.2]⟩

theorem mid_mem (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : (z : ℝ) ≤ 3 / 4) :
    ((z : I) : ℝ) - 1 / 4 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith, by linarith [z.2.2]⟩

theorem top_mem (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (_h₂ : ¬((z : ℝ) ≤ 3 / 4)) :
    (2 : ℝ) * (z : ℝ) - 1 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith, by linarith [z.2.2]⟩

theorem q2_mem (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : (z : ℝ) ≤ 3 / 4) :
    (4 : ℝ) * (z : ℝ) - 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith, by linarith [z.2.2]⟩

theorem r1_mem (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : (z : ℝ) ≤ 3 / 4) :
    (2 : ℝ) * (z : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith, by linarith [z.2.2]⟩

theorem r3_mem (z : I) (h₂ : ¬((z : ℝ) ≤ 3 / 4)) : (4 : ℝ) * (z : ℝ) - 3 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith, by linarith [z.2.2]⟩

/-- The three-piece reparametrization mapping the stacked triple
`β(γδ)` onto the stacked triple `(βγ)δ`. -/
noncomputable def u3val (z : I) : ℝ :=
  if (z : ℝ) ≤ 1 / 2 then ((z : I) : ℝ) / 2
  else if (z : ℝ) ≤ 3 / 4 then ((z : I) : ℝ) - 1 / 4 else (2 : ℝ) * (z : ℝ) - 1

theorem u3val_mem (z : I) : u3val z ∈ Icc (0 : ℝ) 1 := by
  by_cases h : (z : ℝ) ≤ 1 / 2
  · simp only [u3val, if_pos h]
    exact ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
  · by_cases h' : (z : ℝ) ≤ 3 / 4
    · simp only [u3val, if_neg h, if_pos h']
      exact ⟨by linarith, by linarith [z.2.2]⟩
    · simp only [u3val, if_neg h, if_neg h']
      exact ⟨by linarith, by linarith [z.2.2]⟩

noncomputable def u3 (z : I) : I := ⟨u3val z, u3val_mem z⟩

theorem u3val_continuous : Continuous (fun z : I => u3val z) := by
  simp only [u3val]
  refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
  · exact continuous_subtype_val.div continuous_const (fun _ => by norm_num)
  · refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · exact continuous_subtype_val.sub continuous_const
    · have hval : Continuous fun x : I => ((x : I) : ℝ) := continuous_subtype_val
      exact (continuous_const.mul hval).sub continuous_const
    · intro x hx
      show ((x : I) : ℝ) - 1 / 4 = (2 : ℝ) * ((x : I) : ℝ) - 1
      linarith
  · intro x hx
    show ((x : I) : ℝ) / 2
      = if (x : ℝ) ≤ 3 / 4 then ((x : I) : ℝ) - 1 / 4 else (2 : ℝ) * ((x : I) : ℝ) - 1
    rw [if_pos (by linarith)]
    linarith

theorem u3_continuous : Continuous u3 := Continuous.subtype_mk u3val_continuous u3val_mem

theorem u3_eq_half (z : I) (h : (z : ℝ) ≤ 1 / 2) : u3 z = ⟨((z : I) : ℝ) / 2, half_mem z⟩ := by
  refine Subtype.ext ?_
  show u3val z = ((z : I) : ℝ) / 2
  rw [u3val, if_pos h]

theorem u3_eq_mid (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : (z : ℝ) ≤ 3 / 4) :
    u3 z = ⟨((z : I) : ℝ) - 1 / 4, mid_mem z h₁ h₂⟩ := by
  refine Subtype.ext ?_
  show u3val z = ((z : I) : ℝ) - 1 / 4
  rw [u3val, if_neg h₁, if_pos h₂]

theorem u3_eq_top (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : ¬((z : ℝ) ≤ 3 / 4)) :
    u3 z = ⟨(2 : ℝ) * (z : ℝ) - 1, top_mem z h₁ h₂⟩ := by
  refine Subtype.ext ?_
  show u3val z = (2 : ℝ) * (z : ℝ) - 1
  rw [u3val, if_neg h₁, if_neg h₂]

theorem u3_val_half (z : I) (h : (z : ℝ) ≤ 1 / 2) : ((u3 z : I) : ℝ) = ((z : I) : ℝ) / 2 := by
  show u3val z = ((z : I) : ℝ) / 2
  rw [u3val, if_pos h]

theorem u3_val_mid (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : (z : ℝ) ≤ 3 / 4) :
    ((u3 z : I) : ℝ) = ((z : I) : ℝ) - 1 / 4 := by
  show u3val z = ((z : I) : ℝ) - 1 / 4
  rw [u3val, if_neg h₁, if_pos h₂]

theorem u3_val_top (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : ¬((z : ℝ) ≤ 3 / 4)) :
    ((u3 z : I) : ℝ) = (2 : ℝ) * ((z : I) : ℝ) - 1 := by
  show u3val z = (2 : ℝ) * ((z : I) : ℝ) - 1
  rw [u3val, if_neg h₁, if_neg h₂]

theorem u3_zero : u3 0 = 0 := by
  refine Subtype.ext ?_
  show u3val 0 = (0 : ℝ)
  rw [u3val, if_pos (by norm_num : (((0 : I) : I) : ℝ) ≤ 1 / 2)]
  norm_num

theorem u3_one : u3 1 = 1 := by
  refine Subtype.ext ?_
  show u3val 1 = (1 : ℝ)
  rw [u3val, if_neg (by norm_num : ¬((((1 : I) : I) : ℝ) ≤ 1 / 2)),
    if_neg (by norm_num : ¬((((1 : I) : I) : ℝ) ≤ 3 / 4))]
  norm_num

theorem isoDouble_u3_half (z : I) (h : (z : ℝ) ≤ 1 / 2) : isoDouble (u3 z) = z := by
  refine Subtype.ext ?_
  show min ((2 : ℝ) * ((u3 z : I) : ℝ)) 1 = ((z : I) : ℝ)
  rw [u3_val_half z h, min_eq_left (show (2 : ℝ) * (((z : I) : ℝ) / 2) ≤ 1
    by linarith [z.2.2])]
  ring

theorem isoDouble_u3_mid (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : (z : ℝ) ≤ 3 / 4) :
    isoDouble (u3 z) = ⟨(2 : ℝ) * ((z : I) : ℝ) - 1 / 2, r1_mem z h₁ h₂⟩ := by
  refine Subtype.ext ?_
  show min ((2 : ℝ) * ((u3 z : I) : ℝ)) 1 = (2 : ℝ) * ((z : I) : ℝ) - 1 / 2
  rw [u3_val_mid z h₁ h₂,
    min_eq_left (show (2 : ℝ) * (((z : I) : ℝ) - 1 / 4) ≤ 1 by linarith)]
  ring

theorem isoDoubleSub_u3_top (z : I) (h : ¬((z : ℝ) ≤ 3 / 4)) :
    isoDoubleSub (u3 z) = ⟨(4 : ℝ) * ((z : I) : ℝ) - 3, r3_mem z h⟩ := by
  have h₁ : ¬((z : ℝ) ≤ 1 / 2) := by linarith
  refine Subtype.ext ?_
  show max ((2 : ℝ) * ((u3 z : I) : ℝ) - 1) 0 = (4 : ℝ) * ((z : I) : ℝ) - 3
  rw [u3_val_top z h₁ h,
    max_eq_left (show (0 : ℝ) ≤ (2 : ℝ) * ((2 : ℝ) * ((z : I) : ℝ) - 1) - 1
      by ring_nf; linarith)]
  ring

theorem isoDouble_isoDoubleSub_mid (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : (z : ℝ) ≤ 3 / 4) :
    isoDouble (isoDoubleSub z) = ⟨(4 : ℝ) * ((z : I) : ℝ) - 2, q2_mem z h₁ h₂⟩ := by
  have hval : ((isoDoubleSub z : I) : ℝ) = (2 : ℝ) * ((z : I) : ℝ) - 1 := by
    rw [isoDoubleSub_val]
    exact max_eq_left (show (0 : ℝ) ≤ (2 : ℝ) * ((z : I) : ℝ) - 1 by linarith)
  refine Subtype.ext ?_
  show min ((2 : ℝ) * ((isoDoubleSub z : I) : ℝ)) 1 = (4 : ℝ) * ((z : I) : ℝ) - 2
  rw [hval, min_eq_left (show (2 : ℝ) * ((2 : ℝ) * ((z : I) : ℝ) - 1) ≤ 1
    by ring_nf; linarith)]
  ring

theorem isoDoubleSub_of_r1 (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2)) (h₂ : (z : ℝ) ≤ 3 / 4) :
    isoDoubleSub (⟨(2 : ℝ) * ((z : I) : ℝ) - 1 / 2, r1_mem z h₁ h₂⟩ : I)
      = ⟨(4 : ℝ) * ((z : I) : ℝ) - 2, q2_mem z h₁ h₂⟩ := by
  refine Subtype.ext ?_
  show max ((2 : ℝ) * ((2 : ℝ) * ((z : I) : ℝ) - 1 / 2) - 1) 0
    = (4 : ℝ) * ((z : I) : ℝ) - 2
  rw [max_eq_left (show (0 : ℝ) ≤ (2 : ℝ) * ((2 : ℝ) * ((z : I) : ℝ) - 1 / 2) - 1
    by ring_nf; linarith)]
  ring

theorem isoDoubleSub_of_top (z : I) (h : ¬((z : ℝ) ≤ 3 / 4)) :
    isoDoubleSub (isoDoubleSub z) = ⟨(4 : ℝ) * ((z : I) : ℝ) - 3, r3_mem z h⟩ := by
  have hval : ((isoDoubleSub z : I) : ℝ) = (2 : ℝ) * ((z : I) : ℝ) - 1 := by
    rw [isoDoubleSub_val]
    exact max_eq_left (show (0 : ℝ) ≤ (2 : ℝ) * ((z : I) : ℝ) - 1 by linarith)
  refine Subtype.ext ?_
  show max ((2 : ℝ) * ((isoDoubleSub z : I) : ℝ) - 1) 0 = (4 : ℝ) * ((z : I) : ℝ) - 3
  rw [hval, max_eq_left (show (0 : ℝ) ≤ (2 : ℝ) * ((2 : ℝ) * ((z : I) : ℝ) - 1) - 1
    by ring_nf; linarith)]
  ring

theorem isoDoubleSub_isoDouble_u3_mid (z : I) (h₁ : ¬((z : ℝ) ≤ 1 / 2))
    (h₂ : (z : ℝ) ≤ 3 / 4) :
    isoDoubleSub (isoDouble (u3 z)) = ⟨(4 : ℝ) * ((z : I) : ℝ) - 2, q2_mem z h₁ h₂⟩ := by
  rw [isoDouble_u3_mid z h₁ h₂]
  exact isoDoubleSub_of_r1 z h₁ h₂

theorem concat_assoc_π {n : ℕ} (β γ δ : GeoBraid n) :
    (concat β (concat γ δ)).π = (concat (concat β γ) δ).π := by
  rw [concat_π, concat_π, concat_π]
  exact (Equiv.trans_assoc β.π γ.π δ.π).symm

/-- The strand-level identity `(β(γδ))(z) = ((βγ)δ)(u3 z)` underlying the
associativity isotopy. -/
theorem concat_assoc_strand {n : ℕ} (β γ δ : GeoBraid n) (i : Fin n) (z : I) :
    (concat β (concat γ δ)).strand i z = (concat (concat β γ) δ).strand i (u3 z) := by
  by_cases h2 : (z : ℝ) ≤ 1 / 2
  · have hL : (concat β (concat γ δ)).strand i z = β.strand i (isoDouble z) := by
      rw [concat_strand, if_pos h2]
    have hR : (concat (concat β γ) δ).strand i (u3 z) = β.strand i (isoDouble z) := by
      show (if ((u3 z : I) : ℝ) ≤ 1 / 2 then (concat β γ).strand i (isoDouble (u3 z))
        else δ.strand ((concat β γ).π i) (isoDoubleSub (u3 z))) = β.strand i (isoDouble z)
      rw [show ((u3 z : I) : ℝ) = ((z : I) : ℝ) / 2 from u3_val_half z h2,
        if_pos (show ((z : I) : ℝ) / 2 ≤ 1 / 2 by linarith), concat_strand,
        isoDouble_u3_half z h2, if_pos h2]
    rw [hL, hR]
  · by_cases h3 : (z : ℝ) ≤ 3 / 4
    · have hL : (concat β (concat γ δ)).strand i z
          = γ.strand (β.π i) ⟨(4 : ℝ) * ((z : I) : ℝ) - 2, q2_mem z h2 h3⟩ := by
        rw [concat_strand, if_neg h2, concat_strand, isoDoubleSub_val,
          if_pos (max_le (show (2 : ℝ) * ((z : I) : ℝ) - 1 ≤ 1 / 2 by linarith)
            (by norm_num)),
          isoDouble_isoDoubleSub_mid z h2 h3]
      have hR : (concat (concat β γ) δ).strand i (u3 z)
          = γ.strand (β.π i) ⟨(4 : ℝ) * ((z : I) : ℝ) - 2, q2_mem z h2 h3⟩ := by
        show (if ((u3 z : I) : ℝ) ≤ 1 / 2 then (concat β γ).strand i (isoDouble (u3 z))
          else δ.strand ((concat β γ).π i) (isoDoubleSub (u3 z)))
          = γ.strand (β.π i) ⟨(4 : ℝ) * ((z : I) : ℝ) - 2, q2_mem z h2 h3⟩
        rw [show ((u3 z : I) : ℝ) = ((z : I) : ℝ) - 1 / 4 from u3_val_mid z h2 h3,
          if_pos (show ((z : I) : ℝ) - 1 / 4 ≤ 1 / 2 by linarith), concat_strand,
          isoDouble_val, u3_val_mid z h2 h3,
          min_eq_left (show (2 : ℝ) * (((z : I) : ℝ) - 1 / 4) ≤ 1 by linarith),
          if_neg (show ¬((2 : ℝ) * (((z : I) : ℝ) - 1 / 4) ≤ 1 / 2) by linarith),
          isoDoubleSub_isoDouble_u3_mid z h2 h3]
      rw [hL, hR]
    · have hL : (concat β (concat γ δ)).strand i z
          = δ.strand (γ.π (β.π i)) ⟨(4 : ℝ) * ((z : I) : ℝ) - 3, r3_mem z h3⟩ := by
        rw [concat_strand, if_neg h2, concat_strand, isoDoubleSub_val,
          if_neg (fun hc => by rcases max_le_iff.1 hc with ⟨ha, _⟩; linarith),
          isoDoubleSub_of_top z h3]
      have hR : (concat (concat β γ) δ).strand i (u3 z)
          = δ.strand (γ.π (β.π i)) ⟨(4 : ℝ) * ((z : I) : ℝ) - 3, r3_mem z h3⟩ := by
        show (if ((u3 z : I) : ℝ) ≤ 1 / 2 then (concat β γ).strand i (isoDouble (u3 z))
          else δ.strand (γ.π (β.π i)) (isoDoubleSub (u3 z)))
          = δ.strand (γ.π (β.π i)) ⟨(4 : ℝ) * ((z : I) : ℝ) - 3, r3_mem z h3⟩
        rw [show ((u3 z : I) : ℝ) = (2 : ℝ) * ((z : I) : ℝ) - 1 from u3_val_top z h2 h3,
          if_neg (show ¬((2 : ℝ) * ((z : I) : ℝ) - 1 ≤ 1 / 2) by linarith),
          isoDoubleSub_u3_top z h3]
      rw [hL, hR]

/-- Proposição 2.3.3: the product of geometric braids is associative up to
isotopy, via the reparametrization `u3`. -/
theorem mul_assoc_geo {n : ℕ} (β γ δ : GeoBraid n) :
    Isotopic (concat (concat β γ) δ) (concat β (concat γ δ)) :=
  isotopic_reparam (concat (concat β γ) δ) (concat β (concat γ δ)) u3 u3_continuous
    u3_zero u3_one (fun i z => concat_assoc_strand β γ δ i z) (concat_assoc_π β γ δ)

/-! ### The braid group as a quotient: multiplication, unit, inverse -/

/-- The well-defined product on isotopy classes. -/
noncomputable def mulBraid {n : ℕ} (x y : BraidGroup n) : BraidGroup n :=
  Quotient.liftOn₂ x y (fun β γ => braidClass (concat β γ))
    (fun _β γ β' _γ' hb hg =>
      Quotient.sound (isotopic_trans (isotopic_concat_left hb γ) (isotopic_concat_right β' hg)))

/-- The well-defined inverse on isotopy classes. -/
noncomputable def invBraid {n : ℕ} (x : BraidGroup n) : BraidGroup n :=
  Quotient.lift (fun β => braidClass (braidInv β))
    (fun _β _β' hb => Quotient.sound (isotopic_braidInv hb)) x

theorem mulBraid_mk {n : ℕ} (β γ : GeoBraid n) :
    mulBraid (braidClass β) (braidClass γ) = braidClass (concat β γ) := rfl

theorem invBraid_mk {n : ℕ} (β : GeoBraid n) :
    invBraid (braidClass β) = braidClass (braidInv β) := rfl

noncomputable instance instMulBraidGroup (n : ℕ) : Mul (BraidGroup n) := ⟨mulBraid⟩

noncomputable instance instOneBraidGroup (n : ℕ) : One (BraidGroup n) :=
  ⟨braidClass (trivialBraid n)⟩

noncomputable instance instInvBraidGroup (n : ℕ) : Inv (BraidGroup n) := ⟨invBraid⟩

theorem one_mul_class (n : ℕ) (x : BraidGroup n) : 1 * x = x := by
  refine Quotient.inductionOn x fun β => ?_
  show mulBraid (braidClass (trivialBraid n)) (braidClass β) = braidClass β
  rw [mulBraid_mk]
  exact Quotient.sound (isotopic_symm (one_mul_geo n β))

theorem mul_one_class (n : ℕ) (x : BraidGroup n) : x * 1 = x := by
  refine Quotient.inductionOn x fun β => ?_
  show mulBraid (braidClass β) (braidClass (trivialBraid n)) = braidClass β
  rw [mulBraid_mk]
  exact Quotient.sound (isotopic_symm (mul_one_geo n β))

theorem mul_assoc_class (n : ℕ) (x y z : BraidGroup n) : x * y * z = x * (y * z) := by
  refine Quotient.inductionOn₃ x y z fun β γ δ => ?_
  show mulBraid (mulBraid (braidClass β) (braidClass γ)) (braidClass δ)
    = mulBraid (braidClass β) (mulBraid (braidClass γ) (braidClass δ))
  rw [mulBraid_mk, mulBraid_mk, mulBraid_mk, mulBraid_mk]
  exact Quotient.sound (mul_assoc_geo β γ δ)

theorem inv_mul_cancel_class (n : ℕ) (x : BraidGroup n) : x⁻¹ * x = 1 := by
  refine Quotient.inductionOn x fun β => ?_
  show mulBraid (invBraid (braidClass β)) (braidClass β) = braidClass (trivialBraid n)
  rw [invBraid_mk, mulBraid_mk]
  exact Quotient.sound (isotopic_inv_mul β)

theorem mul_inv_cancel_class (n : ℕ) (x : BraidGroup n) : x * x⁻¹ = 1 := by
  refine Quotient.inductionOn x fun β => ?_
  show mulBraid (braidClass β) (invBraid (braidClass β)) = braidClass (trivialBraid n)
  rw [invBraid_mk, mulBraid_mk]
  exact Quotient.sound (isotopic_mul_inv β)

/-! ### The group structure on `B_n` (Teorema 2.3.6) -/

noncomputable instance instMonoidBraidGroup (n : ℕ) : Monoid (BraidGroup n) where
  mul_assoc := mul_assoc_class n
  one_mul := one_mul_class n
  mul_one := mul_one_class n

noncomputable instance instDivInvMonoidBraidGroup (n : ℕ) : DivInvMonoid (BraidGroup n) :=
  { instMonoidBraidGroup n, instInvBraidGroup n with }

noncomputable instance instGroupBraidGroup (n : ℕ) : Group (BraidGroup n) :=
  { instDivInvMonoidBraidGroup n with inv_mul_cancel := inv_mul_cancel_class n }

end BraidDisk


