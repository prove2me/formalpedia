-- Prove2me | Definitions.hex_32.hex_3c.Def_NCTBatch220
-- name    : NCTBatch220
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:49:44.340985+00:00
-- url     : https://prove2.me/theorems/323cf2e6-224f-524c-a182-48d6456c1a43
-- title:
--   Separating the two point coordinates
-- statement:
--   The averaging identities allow the two point variables in the global measurement comparison to vary independently. This reduces the error estimate to the separate point relations.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/PauliBinaryInterface.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.Separate, MIPRE.Background.QLD.PauliBooleanCorrect, MIPRE.Background.QLD.PauliBooleanDispatch, MIPRE.Background.QLD.PauliBooleanRaw.

import Definitions.hex_ed.hex_65.Def_NCTBatch211
import Definitions.hex_5a.hex_01.Def_NCTBatch221
import Definitions.hex_d5.hex_0a.Def_NCTBatch205

/- MIPRE.Background.QLD.Separate -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Separating the two point variables (`lem:qld-global-separate`)

An outcome `g = α g₁ + β g₂` of the global measurement that is linear in the combining
coordinates (`IsLinAB`, `lem:qld-global-linear`) is *good* when `g₁` reads only the `x` block and
`g₂` only the `z` block: `g = α g_X(x) + β g_Z(z)` (`IsGood`). This file bounds the weight of the
linear outcomes that are not good, from the two ordered-product estimates of
`lem:qld-global-products`: the order `X_a Z_b` controls the outcomes whose `g₂` reads a coordinate
outside the `z` block, and the order `Z_b X_a` those whose `g₁` reads a coordinate outside the `x`
block.

## The argument

For a linear outcome and a base point `u₀`, the fibre `{αa + βb = α g₁(u₀) + β g₂(u₀)}` always
contains the diagonal pair `(g₁(u₀), g₂(u₀))`, and contains any other pair for at most `q` of the
`q²` values of `(α, β)`. So the average over `(α, β)` of `‖(S ⊗ B_u(g(u))) Φ‖²` is at most
`2/q · ⟨S⟩ + W(g₁(u₀), g₂(u₀))`, with `W(a, b) = ‖(S ⊗ X_a Z_b) Φ‖² ≤ ⟨S ⊗ Z_b⟩`. Averaging over
`u₀`, read as a uniform `z` block with the other coordinates uniform and independent
(`sum_uniform_mixOn`): for fixed `z`, `u ↦ g₂(u)` is a polynomial in the other coordinates
(`LowIndDegPoly.restrictOff`) which, if `g₂` reads a coordinate outside the `z` block, is
non-constant except for a set of `z` of probability at most `4md/q` (Schwartz--Zippel on a
nonzero coefficient), and where it is non-constant each value `b` is taken with probability at
most `4md/q`, so `E ⟨S ⊗ Z_{g₂(u)}(z)⟩ ≤ 8md/q · ⟨S⟩`. Altogether
`E_u ‖(S ⊗ B_u(g(u))) Φ‖² ≤ η ⟨S⟩` with `η = (2 + 8md)/q`, and the assembly of
`lem:qld-global-linear` gives `(1 - 2η) · (weight of these outcomes) ≤ 2Δ`. The other block is
the mirror image, with the roles of `(X, a, α)` and `(Z, b, β)` exchanged.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). As in
`MIPRE/Background/QLD/Linear.lean`, the state is that of a bipartite model `K` (the model in which
the low individual degree test is applied, `padModel`, or any other), the outcome `G_g` is a
projection of the first player's algebra, the families `X`, `Z` are projective measurements of the
second player's, `G_g ⊗ D` is `K.πA (G.op g) * K.πB D`, and the expectations `⟨S ⊗ D⟩` are Born
probabilities `K.bornProb S D`. The diagonal weight bound `Z X Z ≤ Z` holds in any star-ordered
ring, `Z (1 - X) Z` being a conjugate of a nonnegative element. The polynomial half is unchanged.
-/

noncomputable section

/-! ## Coefficient vectors: constants, differences, restriction to a block -/

namespace MIPRE.LIDT

open Finset

variable {F : Type*} [Field F] {n d : ℕ}

theorem LowIndDegPoly.eval_zero (u : Point F n) :
    (0 : LowIndDegPoly (F := F) (m := n) (d := d)).eval u = 0 := by
  simp [LowIndDegPoly.eval]

/-- The constant coefficient vector. -/
def LowIndDegPoly.const (c : F) : LowIndDegPoly (F := F) (m := n) (d := d) :=
  fun e => if e = 0 then c else 0

theorem LowIndDegPoly.eval_const (c : F) (u : Point F n) :
    (LowIndDegPoly.const (n := n) (d := d) c).eval u = c := by
  classical
  simp only [LowIndDegPoly.eval, LowIndDegPoly.const]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro e _ he
    simp [he]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A coefficient vector on a pattern not supported in `T` is zero. -/
theorem LowIndDegPoly.coef_eq_zero_of_not (g : LowIndDegPoly (F := F) (m := n) (d := d))
    {T : Finset (Fin n)} {t : Fin n → Fin (d + 1)} (h : ¬ ∀ k ∉ T, t k = 0) : g.coef T t = 0 := by
  funext e
  rw [LowIndDegPoly.coef, if_neg fun hc => h hc.2]
  rfl

/-- **Substituting the coordinates in `T` by those of `z`**: the coefficient vector, in the
variables off `T`, of `u ↦ g(z on T, u off T)`. -/
def LowIndDegPoly.restrictOff (g : LowIndDegPoly (F := F) (m := n) (d := d)) (T : Finset (Fin n))
    (z : Point F n) : LowIndDegPoly (F := F) (m := n) (d := d) :=
  fun e => if ∀ k ∈ T, e k = 0 then (g.coef Tᶜ e).eval z else 0

theorem LowIndDegPoly.restrictOff_apply_of (g : LowIndDegPoly (F := F) (m := n) (d := d))
    (T : Finset (Fin n)) (z : Point F n) {e : Fin n → Fin (d + 1)} (h : ∀ k ∈ T, e k = 0) :
    g.restrictOff T z e = (g.coef Tᶜ e).eval z := if_pos h

/-- The restricted vector evaluates as `g` at the point with the `T` coordinates from `z`. -/
theorem LowIndDegPoly.eval_restrictOff (g : LowIndDegPoly (F := F) (m := n) (d := d))
    (T : Finset (Fin n)) (z u : Point F n) :
    (g.restrictOff T z).eval u = g.eval (fun k => if k ∈ T then z k else u k) := by
  classical
  show (∑ e, g.restrictOff T z e * ∏ k, u k ^ (e k : ℕ)) = _
  rw [LowIndDegPoly.eval_eq_sum_coef g Tᶜ]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : ∀ k ∈ T, t k = 0
  · rw [LowIndDegPoly.restrictOff, if_pos h,
      LowIndDegPoly.eval_coef_of_eq_off g Tᶜ t (u' := z)
        (fun k hk => if_pos (not_not.mp (mt Finset.mem_compl.mpr hk)))]
    have hprod : ∏ k ∈ Tᶜ, (if k ∈ T then z k else u k) ^ (t k : ℕ) = ∏ k, u k ^ (t k : ℕ) := by
      rw [Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.mem_compl.mp hk)]]
      exact Finset.prod_subset (Finset.subset_univ _) fun k _ hk => by
        rw [h k (not_not.mp (mt Finset.mem_compl.mpr hk)), Fin.val_zero, pow_zero]
    rw [hprod, mul_comm]
  · have h' : ¬ ∀ k ∉ Tᶜ, t k = 0 := fun h' =>
      h fun k hk => h' k fun hc => Finset.mem_compl.mp hc hk
    rw [LowIndDegPoly.restrictOff, if_neg h, LowIndDegPoly.coef_eq_zero_of_not g h',
      LowIndDegPoly.eval_zero, zero_mul, mul_zero]

/-- **Dependence on a coordinate outside `T`**: some monomial of `g` has a nonzero exponent off
`T`. -/
def LowIndDegPoly.DepOutside (g : LowIndDegPoly (F := F) (m := n) (d := d)) (T : Finset (Fin n)) :
    Prop :=
  ∃ e, g e ≠ 0 ∧ ∃ k ∉ T, e k ≠ 0

/-- A vector depending on a coordinate off `T` has a nonzero coefficient vector at a nonzero pattern
supported off `T`. -/
theorem LowIndDegPoly.exists_coef_ne_zero_of_depOutside
    {g : LowIndDegPoly (F := F) (m := n) (d := d)} {T : Finset (Fin n)} (h : g.DepOutside T) :
    ∃ t : Fin n → Fin (d + 1), (∀ k ∈ T, t k = 0) ∧ t ≠ 0 ∧ g.coef Tᶜ t ≠ 0 := by
  classical
  obtain ⟨e, he, k, hk, hek⟩ := h
  refine ⟨maskOn Tᶜ e, fun k' hk' => maskOn_apply_of_not e fun hc => Finset.mem_compl.mp hc hk',
    ?_, ?_⟩
  · intro h0
    apply hek
    have := congrArg (fun t => t k) h0
    simp only [maskOn, if_pos (Finset.mem_compl.mpr hk), Pi.zero_apply] at this
    exact this
  · intro h0
    apply he
    rw [← LowIndDegPoly.coef_maskOff g Tᶜ e, h0]
    rfl

instance [DecidableEq F] (g : LowIndDegPoly (F := F) (m := n) (d := d)) (T : Finset (Fin n)) :
    Decidable (g.DepOutside T) :=
  inferInstanceAs (Decidable (∃ e, g e ≠ 0 ∧ ∃ k ∉ T, e k ≠ 0))

end MIPRE.LIDT

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT

/-! ## Exchanging a block of coordinates -/

section Mix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [NeZero m]

/-- The point with the coordinates in `T` taken from `u'` and the others from `u`. -/
def mixOn (T : Finset (Fin (4 * m))) (u u' : Point F (4 * m)) : Point F (4 * m) :=
  fun i => if i ∈ T then u' i else u i

omit [Field F] [Fintype F] [DecidableEq F] [NeZero m] in
theorem mixOn_mixOn (T : Finset (Fin (4 * m))) (u u' : Point F (4 * m)) :
    mixOn T (mixOn T u u') (mixOn T u' u) = u := by
  funext i
  unfold mixOn
  split_ifs <;> rfl

/-- The involution of pairs of points that exchanges their coordinates in `T`. -/
def mixOnSwap (T : Finset (Fin (4 * m))) :
    Point F (4 * m) × Point F (4 * m) ≃ Point F (4 * m) × Point F (4 * m) where
  toFun p := (mixOn T p.1 p.2, mixOn T p.2 p.1)
  invFun p := (mixOn T p.1 p.2, mixOn T p.2 p.1)
  left_inv p := Prod.ext (mixOn_mixOn T p.1 p.2) (mixOn_mixOn T p.2 p.1)
  right_inv p := Prod.ext (mixOn_mixOn T p.1 p.2) (mixOn_mixOn T p.2 p.1)

omit [Field F] [DecidableEq F] [NeZero m] in
theorem sum_mixOn (T : Finset (Fin (4 * m))) (f : Point F (4 * m) → ℝ) :
    ∑ u' : Point F (4 * m), ∑ u : Point F (4 * m), f (mixOn T u u')
      = (Fintype.card (Point F (4 * m)) : ℝ) * ∑ u, f u := by
  have h := Equiv.sum_comp (mixOnSwap T) (fun p : Point F (4 * m) × Point F (4 * m) => f p.1)
  simp only [mixOnSwap, Equiv.coe_fn_mk] at h
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', h, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

omit [DecidableEq F] [NeZero m] in
/-- **A uniform point is a uniform block with the other coordinates uniform and independent.** -/
theorem sum_uniform_mixOn (T : Finset (Fin (4 * m))) (f : Point F (4 * m) → ℝ) :
    ∑ u, uniform (Point F (4 * m)) u * f u
      = ∑ u', uniform (Point F (4 * m)) u'
          * ∑ u, uniform (Point F (4 * m)) u * f (mixOn T u u') := by
  have hN : (Fintype.card (Point F (4 * m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniform, ← Finset.mul_sum]
  rw [sum_mixOn]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]

omit [Fintype F] [DecidableEq F] [NeZero m] in
theorem eval_mixOn {d : ℕ} (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d))
    (T : Finset (Fin (4 * m))) (u u' : Point F (4 * m)) :
    g.eval (mixOn T u u') = (g.restrictOff T u').eval u :=
  (LowIndDegPoly.eval_restrictOff g T u' u).symm

/-- The positions of the `z` block. -/
def zSet : Finset (Fin (4 * m)) := univ.image (zIdx m)

/-- The positions of the `x` block. -/
def xSet : Finset (Fin (4 * m)) := univ.image (xIdx m)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem zIdx_mem_zSet (i : Fin m) : zIdx m i ∈ zSet := Finset.mem_image_of_mem _ (mem_univ i)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem xIdx_mem_xSet (i : Fin m) : xIdx m i ∈ xSet := Finset.mem_image_of_mem _ (mem_univ i)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem zBlk_mixOn_zSet (u u' : Point F (4 * m)) : zBlk (mixOn zSet u u') = zBlk u' :=
  funext fun i => if_pos (zIdx_mem_zSet i)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem xBlk_mixOn_xSet (u u' : Point F (4 * m)) : xBlk (mixOn xSet u u') = xBlk u' :=
  funext fun i => if_pos (xIdx_mem_xSet i)

end Mix

/-! ## The two coefficient polynomials of a linear outcome -/

section Lin

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-- The exponent `1`. -/
def oneD (hd : 1 ≤ d) : Fin (d + 1) := ⟨1, Nat.lt_succ_of_le hd⟩

/-- The coefficient of `α` in an outcome: a polynomial in the coordinates other than `α, β`. -/
def gA (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) :
    LowIndDegPoly (F := F) (m := 4 * m) (d := d) :=
  g.coef abSet (patAB (oneD hd) 0)

/-- The coefficient of `β` in an outcome. -/
def gB (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) :
    LowIndDegPoly (F := F) (m := 4 * m) (d := d) :=
  g.coef abSet (patAB 0 (oneD hd))

omit [Field F] [Fintype F] [DecidableEq F] in
theorem patch_abSet_aIdx (t e : Fin (4 * m) → Fin (d + 1)) :
    patch abSet t e (aIdx m) = t (aIdx m) := if_pos (mem_abSet.mpr (Or.inl rfl))

omit [Field F] [Fintype F] [DecidableEq F] in
theorem patch_abSet_bIdx (t e : Fin (4 * m) → Fin (d + 1)) :
    patch abSet t e (bIdx m) = t (bIdx m) := if_pos (mem_abSet.mpr (Or.inr rfl))

omit [Fintype F] [DecidableEq F] in
/-- A linear outcome has no coefficient at a non-linear pattern. -/
theorem coef_patAB_eq_zero_of_isLinAB {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hg : IsLinAB g) {i j : Fin (d + 1)}
    (hij : ¬ (((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = 1))) :
    g.coef abSet (patAB i j) = 0 := by
  funext e
  rw [LowIndDegPoly.coef]
  split_ifs with h
  · refine hg _ ?_
    rw [patch_abSet_aIdx, patch_abSet_bIdx, patAB_aIdx, patAB_bIdx]
    exact hij
  · rfl

omit [Fintype F] [DecidableEq F] in
/-- **A linear outcome read at the combining coordinates is the linear form of its two
coefficients.** -/
theorem pAB_eq_linAB_of_isLinAB (hd : 1 ≤ d) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hg : IsLinAB g) (u₀ : Point F (4 * m)) :
    pAB g u₀ = linAB hd ((gA hd g).eval u₀) ((gB hd g).eval u₀) := by
  funext t2
  simp only [pAB, linAB]
  by_cases h1 : t2 = e10 hd
  · subst h1
    rw [if_pos rfl]
    simp only [e10, Matrix.cons_val_zero, Matrix.cons_val_one, gA, oneD]
  · rw [if_neg h1]
    by_cases h2 : t2 = e01 hd
    · subst h2
      rw [if_pos rfl]
      simp only [e01, Matrix.cons_val_zero, Matrix.cons_val_one, gB, oneD]
    · rw [if_neg h2]
      have hij : ¬ (((t2 0 : ℕ) = 1 ∧ (t2 1 : ℕ) = 0) ∨ ((t2 0 : ℕ) = 0 ∧ (t2 1 : ℕ) = 1)) := by
        rintro (⟨h0, h1'⟩ | ⟨h0, h1'⟩)
        · apply h1
          rw [← vec_two_eq t2]
          simp only [e10]
          congr 1
          · exact Fin.ext h0
          · congr 1
            exact Fin.ext h1'
        · apply h2
          rw [← vec_two_eq t2]
          simp only [e01]
          congr 1
          · exact Fin.ext h0
          · congr 1
            exact Fin.ext h1'
      rw [coef_patAB_eq_zero_of_isLinAB hg hij, LowIndDegPoly.eval_zero]

omit [Fintype F] [DecidableEq F] in
theorem eval_setAB_of_isLinAB (hd : 1 ≤ d) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hg : IsLinAB g) (u₀ : Point F (4 * m)) (α β : F) :
    g.eval (setAB u₀ α β) = α * (gA hd g).eval u₀ + β * (gB hd g).eval u₀ := by
  rw [← eval_pAB, pAB_eq_linAB_of_isLinAB hd hg, eval_linAB]

/-- **The good outcomes**: `g = α g_X(x) + β g_Z(z)`, with `g_X` reading only the `x` block and
`g_Z` only the `z` block. -/
def IsGood (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) : Prop :=
  ∀ e : Fin (4 * m) → Fin (d + 1), g e ≠ 0 →
    ((e (aIdx m) : ℕ) = 1 ∧ (e (bIdx m) : ℕ) = 0 ∧ ∀ k, k ∉ xSet → k ≠ aIdx m → e k = 0)
    ∨ ((e (aIdx m) : ℕ) = 0 ∧ (e (bIdx m) : ℕ) = 1 ∧ ∀ k, k ∉ zSet → k ≠ bIdx m → e k = 0)

instance : DecidablePred (IsGood (F := F) (m := m) (d := d)) := fun g =>
  inferInstanceAs (Decidable (∀ e : Fin (4 * m) → Fin (d + 1), g e ≠ 0 →
    ((e (aIdx m) : ℕ) = 1 ∧ (e (bIdx m) : ℕ) = 0 ∧ ∀ k, k ∉ xSet → k ≠ aIdx m → e k = 0)
    ∨ ((e (aIdx m) : ℕ) = 0 ∧ (e (bIdx m) : ℕ) = 1 ∧ ∀ k, k ∉ zSet → k ≠ bIdx m → e k = 0)))

omit [Fintype F] [DecidableEq F] in
/-- A linear outcome whose coefficient of `α` reads only the `x` block and whose coefficient of
`β` reads only the `z` block is good. -/
theorem isGood_of (hd : 1 ≤ d) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hlin : IsLinAB g) (hA : ¬ (gA hd g).DepOutside xSet) (hB : ¬ (gB hd g).DepOutside zSet) :
    IsGood g := by
  intro e he
  have hpat : (((e (aIdx m) : ℕ) = 1 ∧ (e (bIdx m) : ℕ) = 0)
      ∨ ((e (aIdx m) : ℕ) = 0 ∧ (e (bIdx m) : ℕ) = 1)) := by
    by_contra h
    exact he (hlin e h)
  have hcoef : ∀ t : Fin (4 * m) → Fin (d + 1), patAB (e (aIdx m)) (e (bIdx m)) = t →
      g.coef abSet t (maskOff abSet e) = g e := fun t ht => by
    rw [← ht, patAB_eq_maskOn, LowIndDegPoly.coef_maskOff]
  rcases hpat with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · have ha : e (aIdx m) = oneD hd := Fin.ext h1
    have hb : e (bIdx m) = 0 := Fin.ext (by rw [h0, Fin.val_zero])
    left
    refine ⟨h1, h0, fun k hk hka => ?_⟩
    by_contra hek
    apply hA
    refine ⟨maskOff abSet e, ?_, k, hk, ?_⟩
    · rw [gA, hcoef (patAB (oneD hd) 0) (by rw [ha, hb])]
      exact he
    · have hkb : k ≠ bIdx m := fun hkb => hek (by rw [hkb, hb])
      rw [maskOff, if_neg (fun hk' => (mem_abSet.mp hk').elim hka hkb)]
      exact hek
  · have ha : e (aIdx m) = 0 := Fin.ext (by rw [h0, Fin.val_zero])
    have hb : e (bIdx m) = oneD hd := Fin.ext h1
    right
    refine ⟨h0, h1, fun k hk hkb => ?_⟩
    by_contra hek
    apply hB
    refine ⟨maskOff abSet e, ?_, k, hk, ?_⟩
    · rw [gB, hcoef (patAB 0 (oneD hd)) (by rw [ha, hb])]
      exact he
    · have hka : k ≠ aIdx m := fun hka => hek (by rw [hka, ha])
      rw [maskOff, if_neg (fun hk' => (mem_abSet.mp hk').elim hka hkb)]
      exact hek

omit [Fintype F] [DecidableEq F] in
/-- An outcome that is not good is not linear, or is linear with a coefficient reading a
coordinate outside its block. -/
theorem not_isGood_cases (hd : 1 ≤ d) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hg : ¬ IsGood g) :
    ¬ IsLinAB g ∨ (IsLinAB g ∧ (gB hd g).DepOutside zSet)
      ∨ (IsLinAB g ∧ (gA hd g).DepOutside xSet) := by
  by_cases hlin : IsLinAB g
  · by_cases hB : (gB hd g).DepOutside zSet
    · exact Or.inr (Or.inl ⟨hlin, hB⟩)
    · by_cases hA : (gA hd g).DepOutside xSet
      · exact Or.inr (Or.inr ⟨hlin, hA⟩)
      · exact absurd (isGood_of hd hlin hA hB) hg
  · exact Or.inl hlin

end Lin

/-! ## The linear fibre and the diagonal weight -/

section Fibre

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A nontrivial linear form on `F²` vanishes on at most `q` pairs. -/
theorem card_filter_linear_le {c₁ c₂ : F} (h : ¬ (c₁ = 0 ∧ c₂ = 0)) :
    (univ.filter fun ab : F × F => ab.1 * c₁ + ab.2 * c₂ = 0).card ≤ Fintype.card F := by
  by_cases hc₂ : c₂ = 0
  · have hc₁ : c₁ ≠ 0 := fun hc₁ => h ⟨hc₁, hc₂⟩
    subst hc₂
    refine (Finset.card_le_card_of_injOn (fun ab : F × F => ab.2) (fun _ _ => Finset.mem_univ _)
      ?_).trans_eq Finset.card_univ
    intro ab hab ab' hab' he
    have he' : ab.2 = ab'.2 := he
    have h1 : ab.1 = 0 := by
      have := (mem_filter.mp hab).2
      rw [mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hc₁
    have h2 : ab'.1 = 0 := by
      have := (mem_filter.mp hab').2
      rw [mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hc₁
    exact Prod.ext (h1.trans h2.symm) he'
  · refine (Finset.card_le_card_of_injOn (fun ab : F × F => ab.1) (fun _ _ => Finset.mem_univ _)
      ?_).trans_eq Finset.card_univ
    intro ab hab ab' hab' he
    have he' : ab.1 = ab'.1 := he
    have h1 := (mem_filter.mp hab).2
    have h2 := (mem_filter.mp hab').2
    refine Prod.ext he' (mul_right_cancel₀ hc₂ ?_)
    linear_combination h1 - h2 - c₁ * he'

/-- The order `Z_b X_a` along `(α, β)` is the order `X_a Z_b` with the roles exchanged. -/
theorem ptComb_ordZX_eq {R : Type*} [Ring R] (X' Z' : F → R) (α β c : F) :
    ptComb (ordZX X' Z') α β c = ptComb (ordXZ Z' X') β α c := by
  simp only [ptComb, ordZX, ordXZ]
  refine Finset.sum_equiv (Equiv.prodComm F F) (fun r => ?_) (fun r _ => ?_)
  · simp only [mem_filter, mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm]
  · simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {X' Z' : F → ℬ}

omit [Field F] [DecidableEq F] in
/-- **The diagonal weight**: `‖(S ⊗ X_a Z_b) Φ‖² = ⟨S ⊗ Z_b X_a Z_b⟩ ≤ ⟨S ⊗ Z_b⟩`. -/
theorem snorm_sq_ordXZ_le_bornProb (K : BipartiteModel 𝒞 𝒜 ℬ) {S : 𝒜}
    (hS : IsStarProjection S) (hX : IsPVMIn X') (hZ : IsPVMIn Z') (a b : F) :
    K.snorm (K.πA S * K.πB (X' a * Z' b)) ^ 2 ≤ K.bornProb S (Z' b) := by
  rw [K.snorm_sq_πA_mul_πB hS, star_mul, hX.star_eq, hZ.star_eq,
    show Z' b * X' a * (X' a * Z' b) = Z' b * X' a * Z' b by
      rw [← mul_assoc (Z' b * X' a), mul_assoc (Z' b) (X' a) (X' a), hX.idem]]
  refine bornProb_mono_right K hS.nonneg ?_
  have h2 : 0 ≤ star (Z' b) * (1 - X' a) * Z' b :=
    star_left_conjugate_nonneg (sub_nonneg.mpr (hX.le_one a)) (Z' b)
  rw [hZ.star_eq, mul_sub, mul_one, sub_mul, hZ.idem] at h2
  exact sub_nonneg.mp h2

/-- **The linear fibre**: for the linear form `α a₀ + β b₀`, the fibre always contains the diagonal
pair `(a₀, b₀)`, and any other pair for at most `q` of the `q²` values of `(α, β)`; so the average
over `(α, β)` of the fibre weights is at most `2/q · ⟨S ⊗ 1⟩` plus the diagonal weight. -/
theorem sum_ab_snorm_sq_ordComb_le_of_lin (K : BipartiteModel 𝒞 𝒜 ℬ) {S : 𝒜}
    (hS : IsStarProjection S) (hX : IsPVMIn X') (hZ : IsPVMIn Z') (a₀ b₀ : F) :
    ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S * K.πB (ptComb (ordXZ X' Z') ab.1 ab.2 (ab.1 * a₀ + ab.2 * b₀))) ^ 2
      ≤ 2 / Fintype.card F * K.bornProb S 1
        + K.snorm (K.πA S * K.πB (X' a₀ * Z' b₀)) ^ 2 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹ := by positivity
  have hqi : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  have hwsum := sum_snorm_sq_ordXZ_eq K hS hX hZ
  have hW0 : 0 ≤ K.bornProb S 1 := by
    rw [← hwsum]
    exact Finset.sum_nonneg fun p _ => sq_nonneg _
  have hcount : ∀ p : F × F, ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
      * (if ab.1 * p.1 + ab.2 * p.2 = ab.1 * a₀ + ab.2 * b₀ then (1 : ℝ) else 0)
      ≤ (if p = (a₀, b₀) then (1 : ℝ) else 0) + (Fintype.card F : ℝ)⁻¹ := fun p => by
    rw [← Finset.mul_sum, Finset.sum_boole]
    by_cases hp : p = (a₀, b₀)
    · rw [if_pos hp]
      calc ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
            * ((univ.filter fun ab : F × F =>
                ab.1 * p.1 + ab.2 * p.2 = ab.1 * a₀ + ab.2 * b₀).card : ℝ)
          ≤ ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
              * ((univ : Finset (F × F)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le _ _) hq0
        _ = 1 := by
            rw [Finset.card_univ, Fintype.card_prod]
            push_cast
            field_simp
        _ ≤ 1 + (Fintype.card F : ℝ)⁻¹ := by linarith
    · rw [if_neg hp, zero_add]
      have hset : (univ.filter fun ab : F × F => ab.1 * p.1 + ab.2 * p.2 = ab.1 * a₀ + ab.2 * b₀)
          = univ.filter fun ab : F × F => ab.1 * (p.1 - a₀) + ab.2 * (p.2 - b₀) = 0 := by
        refine Finset.filter_congr fun ab _ => ?_
        constructor <;> intro h <;> linear_combination h
      have hne : ¬ (p.1 - a₀ = 0 ∧ p.2 - b₀ = 0) := fun h =>
        hp (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
      calc ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
            * ((univ.filter fun ab : F × F =>
                ab.1 * p.1 + ab.2 * p.2 = ab.1 * a₀ + ab.2 * b₀).card : ℝ)
          ≤ ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) * (Fintype.card F : ℝ) := by
            rw [hset]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_filter_linear_le hne) hq0
        _ = (Fintype.card F : ℝ)⁻¹ := by field_simp
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun ab : F × F => ab.2 = 0)]
  have h0 : ∑ ab ∈ univ.filter (fun ab : F × F => ab.2 = 0),
      ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S * K.πB (ptComb (ordXZ X' Z') ab.1 ab.2 (ab.1 * a₀ + ab.2 * b₀))) ^ 2
      ≤ (Fintype.card F : ℝ)⁻¹ * K.bornProb S 1 := by
    calc _ ≤ ∑ ab ∈ univ.filter (fun ab : F × F => ab.2 = 0),
          ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) * K.bornProb S 1 :=
          Finset.sum_le_sum fun ab _ => mul_le_mul_of_nonneg_left
            (snorm_sq_ordComb_ordXZ_le K hS hX hZ _ _ _) hq0
      _ = (Fintype.card F : ℝ)⁻¹ * K.bornProb S 1 := by
          rw [Finset.sum_const, card_filter_snd_eq_zero, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
            mul_inv_cancel₀ hq, one_mul]
  have h1 : ∑ ab ∈ univ.filter (fun ab : F × F => ¬ ab.2 = 0),
      ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S * K.πB (ptComb (ordXZ X' Z') ab.1 ab.2 (ab.1 * a₀ + ab.2 * b₀))) ^ 2
      ≤ (Fintype.card F : ℝ)⁻¹ * K.bornProb S 1
        + K.snorm (K.πA S * K.πB (X' a₀ * Z' b₀)) ^ 2 := by
    rw [← Finset.mul_sum, sum_filter_snorm_sq_ordComb_eq K S hX]
    calc _ ≤ ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹) * ∑ p : F × F, ∑ ab : F × F,
            (if ab.1 * p.1 + ab.2 * p.2 = ab.1 * a₀ + ab.2 * b₀ then (1 : ℝ) else 0)
              * K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ab _ _ =>
              mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)) hq0
      _ = ∑ p : F × F, (∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
            * (if ab.1 * p.1 + ab.2 * p.2 = ab.1 * a₀ + ab.2 * b₀ then (1 : ℝ) else 0))
              * K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ab _ => ?_
          ring
      _ ≤ ∑ p : F × F, ((if p = (a₀, b₀) then (1 : ℝ) else 0) + (Fintype.card F : ℝ)⁻¹)
            * K.snorm (K.πA S * K.πB (X' p.1 * Z' p.2)) ^ 2 :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hcount p) (sq_nonneg _)
      _ = K.snorm (K.πA S * K.πB (X' a₀ * Z' b₀)) ^ 2
            + (Fintype.card F : ℝ)⁻¹ * K.bornProb S 1 := by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', mem_univ, if_true]
          rw [← Finset.mul_sum, hwsum]
      _ = _ := add_comm _ _
  calc _ ≤ (Fintype.card F : ℝ)⁻¹ * K.bornProb S 1 + ((Fintype.card F : ℝ)⁻¹ * K.bornProb S 1
        + K.snorm (K.πA S * K.πB (X' a₀ * Z' b₀)) ^ 2) := add_le_add h0 h1
    _ = _ := by ring

end Fibre

/-! ## Conditioning on a block, the two averages and the assembly -/

section Blocks

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]
  {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

omit [NeZero m] in
/-- **Conditioning on a block**: if `Op` reads only the coordinates in `T` and the polynomial `H`
reads some coordinate outside `T`, then `E_u ⟨S ⊗ Op_u(H(u))⟩ ≤ 8md/q · ⟨S ⊗ 1⟩`: for fixed `T`
coordinates, `H` is a non-constant polynomial in the others except with probability `4md/q`, and a
non-constant polynomial takes each value with probability at most `4md/q`. -/
theorem sum_uniform_bornProb_readOn_le {T : Finset (Fin (4 * m))}
    {Op : Point F (4 * m) → F → ℬ} (hOp : ∀ u u', Op (mixOn T u u') = Op u')
    (hpvm : ∀ u, IsPVMIn (Op u)) {H : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hH : H.DepOutside T) (K : BipartiteModel 𝒞 𝒜 ℬ) {S : 𝒜} (hS : 0 ≤ S) :
    ∑ u, uniform (Point F (4 * m)) u * K.bornProb S (Op u (H.eval u))
      ≤ 8 * m * d / Fintype.card F * K.bornProb S 1 := by
  obtain ⟨t₀, ht₀T, ht₀, hcoef⟩ := LowIndDegPoly.exists_coef_ne_zero_of_depOutside hH
  have hW0 : 0 ≤ K.bornProb S 1 := K.bornProb_nonneg hS zero_le_one
  have hη0 : (0 : ℝ) ≤ 4 * m * d / Fintype.card F := by positivity
  rw [sum_uniform_mixOn T]
  have hinner : ∀ u' : Point F (4 * m),
      ∑ u, uniform (Point F (4 * m)) u * K.bornProb S (Op (mixOn T u u') (H.eval (mixOn T u u')))
        ≤ ((if (H.coef Tᶜ t₀).eval u' = 0 then (1 : ℝ) else 0) + 4 * m * d / Fintype.card F)
          * K.bornProb S 1 := by
    intro u'
    simp only [hOp, eval_mixOn]
    split_ifs with h0
    · calc _ ≤ ∑ u, uniform (Point F (4 * m)) u * K.bornProb S 1 :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (bornProb_mono_right K hS
              ((hpvm u').le_one _)) (uniform_nonneg _ _)
        _ = 1 * K.bornProb S 1 := by rw [← Finset.sum_mul, sum_uniform_eq_one]
        _ ≤ (1 + 4 * m * d / Fintype.card F) * K.bornProb S 1 :=
            mul_le_mul_of_nonneg_right (by linarith) hW0
    · rw [zero_add]
      have hne : ∀ b : F, H.restrictOff T u' - LowIndDegPoly.const b ≠ 0 := fun b h => by
        have := congrArg (fun G : LowIndDegPoly (F := F) (m := 4 * m) (d := d) => G t₀) h
        simp only [Pi.sub_apply, Pi.zero_apply, LowIndDegPoly.const, if_neg ht₀, sub_zero,
          LowIndDegPoly.restrictOff_apply_of H T u' ht₀T] at this
        exact h0 this
      have hprob : ∀ b : F, ∑ u, uniform (Point F (4 * m)) u
          * (if (H.restrictOff T u').eval u = b then (1 : ℝ) else 0)
          ≤ 4 * m * d / Fintype.card F := fun b => by
        have h := sum_uniform_eval_eq_zero_le (hne b)
        simp only [LowIndDegPoly.eval_sub, LowIndDegPoly.eval_const, sub_eq_zero] at h
        exact h
      calc ∑ u, uniform (Point F (4 * m)) u * K.bornProb S (Op u' ((H.restrictOff T u').eval u))
          = ∑ u, uniform (Point F (4 * m)) u * ∑ b, (if (H.restrictOff T u').eval u = b
              then (1 : ℝ) else 0) * K.bornProb S (Op u' b) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            congr 1
            rw [Finset.sum_eq_single ((H.restrictOff T u').eval u)]
            · rw [if_pos rfl, one_mul]
            · intro b _ hb
              rw [if_neg (Ne.symm hb), zero_mul]
            · intro h
              exact absurd (mem_univ _) h
        _ = ∑ b, (∑ u, uniform (Point F (4 * m)) u
              * (if (H.restrictOff T u').eval u = b then (1 : ℝ) else 0))
                * K.bornProb S (Op u' b) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            ring
        _ ≤ ∑ b, (4 * m * d / Fintype.card F) * K.bornProb S (Op u' b) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hprob b)
              (K.bornProb_nonneg hS ((hpvm u').nonneg b))
        _ = 4 * m * d / Fintype.card F * K.bornProb S 1 := by
            rw [← Finset.mul_sum, ← K.bornProb_sum_right, (hpvm u').sum_eq_one]
  calc _ ≤ ∑ u', uniform (Point F (4 * m)) u'
        * (((if (H.coef Tᶜ t₀).eval u' = 0 then (1 : ℝ) else 0) + 4 * m * d / Fintype.card F)
          * K.bornProb S 1) :=
        Finset.sum_le_sum fun u' _ => mul_le_mul_of_nonneg_left (hinner u') (uniform_nonneg _ _)
    _ = (∑ u', uniform (Point F (4 * m)) u' * (if (H.coef Tᶜ t₀).eval u' = 0 then (1 : ℝ) else 0))
          * K.bornProb S 1
        + 4 * m * d / Fintype.card F * (∑ u', uniform (Point F (4 * m)) u') * K.bornProb S 1 := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u' _ => by ring
    _ ≤ 4 * m * d / Fintype.card F * K.bornProb S 1
        + 4 * m * d / Fintype.card F * 1 * K.bornProb S 1 := by
        rw [sum_uniform_eq_one]
        exact add_le_add (mul_le_mul_of_nonneg_right (sum_uniform_eval_eq_zero_le hcoef) hW0)
          le_rfl
    _ = 8 * m * d / Fintype.card F * K.bornProb S 1 := by ring

variable {X Z : Point F m → F → ℬ}

/-- **A linear outcome against the order `X_a Z_b`**: the fibre contributes `2/q · ⟨S ⊗ 1⟩`
beyond its diagonal pair, whose weight is at most `E_{u₀} ⟨S ⊗ Z_{g₂(u₀)}(z)⟩`. -/
theorem sum_uniform_snorm_sq_ordComb_XZ_le_of_isLinAB (hd : 1 ≤ d) (K : BipartiteModel 𝒞 𝒜 ℬ)
    {S : 𝒜} (hS : IsStarProjection S) (hX : ∀ x, IsPVMIn (X x))
    (hZ : ∀ z, IsPVMIn (Z z)) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hlin : IsLinAB g) :
    ∑ u, uniform (Point F (4 * m)) u
        * K.snorm (K.πA S * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
      ≤ 2 / Fintype.card F * K.bornProb S 1
        + ∑ u₀, uniform (Point F (4 * m)) u₀
          * K.bornProb S (Z (zBlk u₀) ((gB hd g).eval u₀)) := by
  rw [sum_uniform_setAB]
  have hinner : ∀ u₀ : Point F (4 * m),
      ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S * K.πB (ordComb ordXZ X Z (setAB u₀ ab.1 ab.2)
          (g.eval (setAB u₀ ab.1 ab.2)))) ^ 2
      ≤ 2 / Fintype.card F * K.bornProb S 1
        + K.bornProb S (Z (zBlk u₀) ((gB hd g).eval u₀)) := by
    intro u₀
    have hre : ∀ ab : F × F, ordComb ordXZ X Z (setAB u₀ ab.1 ab.2) (g.eval (setAB u₀ ab.1 ab.2))
        = ptComb (ordXZ (X (xBlk u₀)) (Z (zBlk u₀))) ab.1 ab.2
          (ab.1 * (gA hd g).eval u₀ + ab.2 * (gB hd g).eval u₀) := fun ab => by
      rw [ordComb, xBlk_setAB, zBlk_setAB, alph_setAB, bet_setAB, eval_setAB_of_isLinAB hd hlin]
    simp only [hre]
    exact (sum_ab_snorm_sq_ordComb_le_of_lin K hS (hX _) (hZ _) _ _).trans
      (add_le_add le_rfl (snorm_sq_ordXZ_le_bornProb K hS (hX _) (hZ _) _ _))
  calc _ ≤ ∑ u₀, uniform (Point F (4 * m)) u₀ * (2 / Fintype.card F * K.bornProb S 1
        + K.bornProb S (Z (zBlk u₀) ((gB hd g).eval u₀))) :=
        Finset.sum_le_sum fun u₀ _ => mul_le_mul_of_nonneg_left (hinner u₀) (uniform_nonneg _ _)
    _ = 2 / Fintype.card F * (∑ u₀, uniform (Point F (4 * m)) u₀) * K.bornProb S 1
        + ∑ u₀, uniform (Point F (4 * m)) u₀ * K.bornProb S (Z (zBlk u₀) ((gB hd g).eval u₀)) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u₀ _ => by ring
    _ = _ := by rw [sum_uniform_eq_one, mul_one]

/-- **A linear outcome whose `β` coefficient reads a coordinate outside the `z` block**, against
the order `X_a Z_b`: `E_u ‖(S ⊗ B_u(g(u))) Φ‖² ≤ (2 + 8md)/q · ⟨S ⊗ 1⟩`. -/
theorem sum_uniform_snorm_sq_ordComb_XZ_le_of_depB (hd : 1 ≤ d) (K : BipartiteModel 𝒞 𝒜 ℬ)
    {S : 𝒜} (hS : IsStarProjection S) (hX : ∀ x, IsPVMIn (X x))
    (hZ : ∀ z, IsPVMIn (Z z)) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hlin : IsLinAB g) (hB : (gB hd g).DepOutside zSet) :
    ∑ u, uniform (Point F (4 * m)) u
        * K.snorm (K.πA S * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
      ≤ (2 + 8 * m * d) / Fintype.card F * K.bornProb S 1 := by
  calc _ ≤ 2 / Fintype.card F * K.bornProb S 1
        + ∑ u₀, uniform (Point F (4 * m)) u₀
          * K.bornProb S (Z (zBlk u₀) ((gB hd g).eval u₀)) :=
        sum_uniform_snorm_sq_ordComb_XZ_le_of_isLinAB hd K hS hX hZ hlin
    _ ≤ 2 / Fintype.card F * K.bornProb S 1 + 8 * m * d / Fintype.card F * K.bornProb S 1 :=
        add_le_add le_rfl (sum_uniform_bornProb_readOn_le (Op := fun u => Z (zBlk u))
          (fun u u' => by rw [zBlk_mixOn_zSet]) (fun u => hZ _) hB K hS.nonneg)
    _ = (2 + 8 * m * d) / Fintype.card F * K.bornProb S 1 := by ring

/-- **A linear outcome against the order `Z_b X_a`**: the mirror image, with the roles of
`(X, a, α)` and `(Z, b, β)` exchanged. -/
theorem sum_uniform_snorm_sq_ordComb_ZX_le_of_isLinAB (hd : 1 ≤ d) (K : BipartiteModel 𝒞 𝒜 ℬ)
    {S : 𝒜} (hS : IsStarProjection S) (hX : ∀ x, IsPVMIn (X x))
    (hZ : ∀ z, IsPVMIn (Z z)) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hlin : IsLinAB g) :
    ∑ u, uniform (Point F (4 * m)) u
        * K.snorm (K.πA S * K.πB (ordComb ordZX X Z u (g.eval u))) ^ 2
      ≤ 2 / Fintype.card F * K.bornProb S 1
        + ∑ u₀, uniform (Point F (4 * m)) u₀
          * K.bornProb S (X (xBlk u₀) ((gA hd g).eval u₀)) := by
  rw [sum_uniform_setAB]
  have hinner : ∀ u₀ : Point F (4 * m),
      ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
        * K.snorm (K.πA S * K.πB (ordComb ordZX X Z (setAB u₀ ab.1 ab.2)
          (g.eval (setAB u₀ ab.1 ab.2)))) ^ 2
      ≤ 2 / Fintype.card F * K.bornProb S 1
        + K.bornProb S (X (xBlk u₀) ((gA hd g).eval u₀)) := by
    intro u₀
    have hre : ∀ ab : F × F, ordComb ordZX X Z (setAB u₀ ab.1 ab.2) (g.eval (setAB u₀ ab.1 ab.2))
        = ptComb (ordXZ (Z (zBlk u₀)) (X (xBlk u₀))) ab.2 ab.1
          (ab.2 * (gB hd g).eval u₀ + ab.1 * (gA hd g).eval u₀) := fun ab => by
      rw [ordComb, xBlk_setAB, zBlk_setAB, alph_setAB, bet_setAB, eval_setAB_of_isLinAB hd hlin,
        ptComb_ordZX_eq, add_comm]
    simp only [hre]
    calc _ = ∑ ab : F × F, ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
          * K.snorm (K.πA S
            * K.πB (ptComb (ordXZ (Z (zBlk u₀)) (X (xBlk u₀))) ab.1 ab.2
              (ab.1 * (gB hd g).eval u₀ + ab.2 * (gA hd g).eval u₀))) ^ 2 :=
          Equiv.sum_comp (Equiv.prodComm F F) (fun ab : F × F =>
            ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
              * K.snorm (K.πA S
                * K.πB (ptComb (ordXZ (Z (zBlk u₀)) (X (xBlk u₀))) ab.1 ab.2
                  (ab.1 * (gB hd g).eval u₀ + ab.2 * (gA hd g).eval u₀))) ^ 2)
      _ ≤ 2 / Fintype.card F * K.bornProb S 1 + K.snorm (K.πA S
            * K.πB (Z (zBlk u₀) ((gB hd g).eval u₀) * X (xBlk u₀) ((gA hd g).eval u₀))) ^ 2 :=
          sum_ab_snorm_sq_ordComb_le_of_lin K hS (hZ _) (hX _) _ _
      _ ≤ _ := add_le_add le_rfl (snorm_sq_ordXZ_le_bornProb K hS (hZ _) (hX _) _ _)
  calc _ ≤ ∑ u₀, uniform (Point F (4 * m)) u₀ * (2 / Fintype.card F * K.bornProb S 1
        + K.bornProb S (X (xBlk u₀) ((gA hd g).eval u₀))) :=
        Finset.sum_le_sum fun u₀ _ => mul_le_mul_of_nonneg_left (hinner u₀) (uniform_nonneg _ _)
    _ = 2 / Fintype.card F * (∑ u₀, uniform (Point F (4 * m)) u₀) * K.bornProb S 1
        + ∑ u₀, uniform (Point F (4 * m)) u₀ * K.bornProb S (X (xBlk u₀) ((gA hd g).eval u₀)) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u₀ _ => by ring
    _ = _ := by rw [sum_uniform_eq_one, mul_one]

/-- **A linear outcome whose `α` coefficient reads a coordinate outside the `x` block**, against
the order `Z_b X_a`. -/
theorem sum_uniform_snorm_sq_ordComb_ZX_le_of_depA (hd : 1 ≤ d) (K : BipartiteModel 𝒞 𝒜 ℬ)
    {S : 𝒜} (hS : IsStarProjection S) (hX : ∀ x, IsPVMIn (X x))
    (hZ : ∀ z, IsPVMIn (Z z)) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hlin : IsLinAB g) (hA : (gA hd g).DepOutside xSet) :
    ∑ u, uniform (Point F (4 * m)) u
        * K.snorm (K.πA S * K.πB (ordComb ordZX X Z u (g.eval u))) ^ 2
      ≤ (2 + 8 * m * d) / Fintype.card F * K.bornProb S 1 := by
  calc _ ≤ 2 / Fintype.card F * K.bornProb S 1
        + ∑ u₀, uniform (Point F (4 * m)) u₀
          * K.bornProb S (X (xBlk u₀) ((gA hd g).eval u₀)) :=
        sum_uniform_snorm_sq_ordComb_ZX_le_of_isLinAB hd K hS hX hZ hlin
    _ ≤ 2 / Fintype.card F * K.bornProb S 1 + 8 * m * d / Fintype.card F * K.bornProb S 1 :=
        add_le_add le_rfl (sum_uniform_bornProb_readOn_le (Op := fun u => X (xBlk u))
          (fun u u' => by rw [xBlk_mixOn_xSet]) (fun u => hX _) hA K hS.nonneg)
    _ = (2 + 8 * m * d) / Fintype.card F * K.bornProb S 1 := by ring

omit [DecidableEq F] [NeZero m] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- **The assembly, abstractly**: if every bad outcome has `E_u ‖(G_g ⊗ B_u(g(u))) Φ‖² ≤ η ⟨G_g⟩`
and the products estimate `∑_g E_u ‖(G_g ⊗ (1 - B_u(g(u)))) Φ‖² ≤ Δ` holds, then
`(1 - 2η) · (weight of the bad outcomes) ≤ 2Δ`. -/
theorem sum_bad_mass_le_of_avg (K : BipartiteModel 𝒞 𝒜 ℬ)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (B : Point F (4 * m) → F → ℬ)
    (bad : LowIndDegPoly (F := F) (m := 4 * m) (d := d) → Prop) [DecidablePred bad] {η Δ : ℝ}
    (havg : ∀ g, bad g → ∑ u, uniform (Point F (4 * m)) u
      * K.snorm (K.πA (G.op g) * K.πB (B u (g.eval u))) ^ 2 ≤ η * K.bornProb (G.op g) 1)
    (hprod : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2 ≤ Δ) :
    (1 - 2 * η) * ∑ g ∈ univ.filter bad, K.bornProb (G.op g) 1 ≤ 2 * Δ := by
  have hbad : ∀ g : LowIndDegPoly (F := F) (m := 4 * m) (d := d), bad g →
      (1 - 2 * η) * K.bornProb (G.op g) 1
        ≤ 2 * ∑ u, uniform (Point F (4 * m)) u * K.snorm (K.πA (G.op g)
          * K.πB (1 - B u (g.eval u))) ^ 2 := by
    intro g hg
    have hB := havg g hg
    have hterm : ∀ u : Point F (4 * m), K.bornProb (G.op g) 1
        ≤ 2 * K.snorm (K.πA (G.op g) * K.πB (B u (g.eval u))) ^ 2
          + 2 * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2 := by
      intro u
      have h := snorm_sq_add_le K.toStateModel
        (K.πA (G.op g) * K.πB (B u (g.eval u)))
        (K.πA (G.op g) * K.πB (1 - B u (g.eval u)))
      rwa [← mul_add, ← map_add,
        show B u (g.eval u) + (1 - B u (g.eval u)) = (1 : ℬ) by abel,
        K.snorm_sq_πA_mul_πB (hG.isStarProjection g), star_one, one_mul] at h
    have hw : K.bornProb (G.op g) 1
        = ∑ u, uniform (Point F (4 * m)) u * K.bornProb (G.op g) 1 := by
      rw [← Finset.sum_mul, sum_uniform_eq_one, one_mul]
    have h1 : K.bornProb (G.op g) 1 ≤ ∑ u, uniform (Point F (4 * m)) u
        * (2 * K.snorm (K.πA (G.op g) * K.πB (B u (g.eval u))) ^ 2
          + 2 * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2) := by
      rw [hw]
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hterm u) (uniform_nonneg _ _)
    have h2 : ∑ u, uniform (Point F (4 * m)) u
        * (2 * K.snorm (K.πA (G.op g) * K.πB (B u (g.eval u))) ^ 2
          + 2 * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2)
        = 2 * ∑ u, uniform (Point F (4 * m)) u
            * K.snorm (K.πA (G.op g) * K.πB (B u (g.eval u))) ^ 2
          + 2 * ∑ u, uniform (Point F (4 * m)) u
            * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    linarith [h1, h2, hB]
  calc (1 - 2 * η) * ∑ g ∈ univ.filter bad, K.bornProb (G.op g) 1
      = ∑ g ∈ univ.filter bad, (1 - 2 * η) * K.bornProb (G.op g) 1 := Finset.mul_sum _ _ _
    _ ≤ ∑ g ∈ univ.filter bad, 2 * ∑ u, uniform (Point F (4 * m)) u
          * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2 :=
        Finset.sum_le_sum fun g hg => hbad g (mem_filter.mp hg).2
    _ ≤ ∑ g, 2 * ∑ u, uniform (Point F (4 * m)) u
          * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ =>
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
            mul_nonneg (uniform_nonneg _ _) (sq_nonneg _))
    _ = 2 * ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
          (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Δ := by linarith [hprod]

/-- **`lem:qld-global-separate`, abstract form.** With `η = (2 + 2d + 8md)/q`, if the two
ordered-product estimates hold with bounds `Δ₁` (order `X_a Z_b`) and `Δ₂` (order `Z_b X_a`),
then `(1 - 2η) · (weight of the outcomes that are not good) ≤ 2Δ₁ + 2Δ₂`. -/
theorem sum_not_isGood_mass_le (hd : 1 ≤ d) (K : BipartiteModel 𝒞 𝒜 ℬ)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z)) {Δ₁ Δ₂ : ℝ}
    (hXZ : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 ≤ Δ₁)
    (hZX : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - ordComb ordZX X Z u (g.eval u))) ^ 2 ≤ Δ₂) :
    (1 - 2 * ((2 + 2 * d + 8 * m * d) / Fintype.card F))
        * ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1
      ≤ 2 * Δ₁ + 2 * Δ₂ := by
  have hw0 : ∀ g, 0 ≤ K.bornProb (G.op g) 1 := fun g =>
    K.bornProb_nonneg (hG.nonneg g) zero_le_one
  have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hmd0 : (0 : ℝ) ≤ m * d := mul_nonneg hm0 hd0
  have hη₁ : (1 + 2 * d + 4 * m * d) / (Fintype.card F : ℝ)
      ≤ (2 + 2 * d + 8 * m * d) / Fintype.card F := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ hq0
    linarith
  have hη₂ : (2 + 8 * m * d) / (Fintype.card F : ℝ)
      ≤ (2 + 2 * d + 8 * m * d) / Fintype.card F := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ hq0
    linarith
  -- the two applications of the assembly
  have h₁ := sum_bad_mass_le_of_avg K G hG (ordComb ordXZ X Z)
    (fun g => ¬ IsLinAB g ∨ (IsLinAB g ∧ (gB hd g).DepOutside zSet))
    (η := (2 + 2 * d + 8 * m * d) / Fintype.card F) (fun g hg => by
      rcases hg with hg | ⟨hlin, hB⟩
      · exact (sum_uniform_snorm_sq_ordComb_le_of_not_isLinAB hd K (hG.isStarProjection g) hX hZ
          hg).trans (mul_le_mul_of_nonneg_right hη₁ (hw0 g))
      · exact (sum_uniform_snorm_sq_ordComb_XZ_le_of_depB hd K (hG.isStarProjection g) hX hZ hlin
          hB).trans (mul_le_mul_of_nonneg_right hη₂ (hw0 g))) hXZ
  have h₂ := sum_bad_mass_le_of_avg K G hG (ordComb ordZX X Z)
    (fun g => IsLinAB g ∧ (gA hd g).DepOutside xSet)
    (η := (2 + 2 * d + 8 * m * d) / Fintype.card F) (fun g hg =>
      (sum_uniform_snorm_sq_ordComb_ZX_le_of_depA hd K (hG.isStarProjection g) hX hZ hg.1
        hg.2).trans (mul_le_mul_of_nonneg_right hη₂ (hw0 g))) hZX
  -- the union bound
  have hsub : univ.filter (fun g : LowIndDegPoly (F := F) (m := 4 * m) (d := d) => ¬ IsGood g)
      ⊆ univ.filter (fun g => ¬ IsLinAB g ∨ (IsLinAB g ∧ (gB hd g).DepOutside zSet))
        ∪ univ.filter (fun g => IsLinAB g ∧ (gA hd g).DepOutside xSet) := by
    intro g hg
    rw [mem_filter] at hg
    rw [Finset.mem_union, mem_filter, mem_filter]
    rcases not_isGood_cases hd hg.2 with h | h | h
    · exact Or.inl ⟨mem_univ _, Or.inl h⟩
    · exact Or.inl ⟨mem_univ _, Or.inr h⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have hunion := Finset.sum_union_inter
    (s₁ := univ.filter (fun g : LowIndDegPoly (F := F) (m := 4 * m) (d := d) =>
      ¬ IsLinAB g ∨ (IsLinAB g ∧ (gB hd g).DepOutside zSet)))
    (s₂ := univ.filter (fun g => IsLinAB g ∧ (gA hd g).DepOutside xSet))
    (f := fun g => K.bornProb (G.op g) 1)
  have hinter := Finset.sum_nonneg (s := univ.filter (fun g : LowIndDegPoly (F := F) (m := 4 * m)
    (d := d) => ¬ IsLinAB g ∨ (IsLinAB g ∧ (gB hd g).DepOutside zSet))
      ∩ univ.filter (fun g => IsLinAB g ∧ (gA hd g).DepOutside xSet))
    fun g _ => hw0 g
  have hcover := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun g => K.bornProb (G.op g) 1) fun g _ _ => hw0 g
  have hΔ₁ : 0 ≤ Δ₁ := le_trans (Finset.sum_nonneg fun u _ => mul_nonneg (uniform_nonneg _ _)
    (Finset.sum_nonneg fun g _ => sq_nonneg _)) hXZ
  have hΔ₂ : 0 ≤ Δ₂ := le_trans (Finset.sum_nonneg fun u _ => mul_nonneg (uniform_nonneg _ _)
    (Finset.sum_nonneg fun g _ => sq_nonneg _)) hZX
  by_cases hc : 0 ≤ 1 - 2 * ((2 + 2 * d + 8 * m * d) / (Fintype.card F : ℝ))
  · have hW : ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1
        ≤ ∑ g ∈ univ.filter (fun g => ¬ IsLinAB g ∨ (IsLinAB g ∧ (gB hd g).DepOutside zSet)),
            K.bornProb (G.op g) 1
          + ∑ g ∈ univ.filter (fun g => IsLinAB g ∧ (gA hd g).DepOutside xSet),
            K.bornProb (G.op g) 1 := by linarith
    calc _ ≤ (1 - 2 * ((2 + 2 * d + 8 * m * d) / Fintype.card F))
          * (∑ g ∈ univ.filter (fun g => ¬ IsLinAB g ∨ (IsLinAB g ∧ (gB hd g).DepOutside zSet)),
              K.bornProb (G.op g) 1
            + ∑ g ∈ univ.filter (fun g => IsLinAB g ∧ (gA hd g).DepOutside xSet),
              K.bornProb (G.op g) 1) := mul_le_mul_of_nonneg_left hW hc
      _ ≤ 2 * Δ₁ + 2 * Δ₂ := by rw [mul_add]; exact add_le_add h₁ h₂
  · push Not at hc
    have hsum : 0 ≤ ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1 :=
      Finset.sum_nonneg fun g _ => hw0 g
    have hprod0 := mul_nonneg (neg_nonneg.mpr hc.le) hsum
    linarith

end Blocks

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.PauliBooleanCorrect -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Correctness of the uniform Pauli decision program -/

noncomputable section
namespace MIPRE.QLD.PauliBooleanProgram
open Cost Cost.PolyTimeFun SAT LowDegree LowDegree.BinaryLinear PauliCL
  PauliAnswerProgram PauliQuestionProgram PauliArithmeticProgram

def encodedInput {k m : ℕ} (E : BinField k) (j : ℕ) (T U : Ty)
    (x y : Coord m → E.carrier) (a b : Answer E.carrier m 1) : Input :=
  ((unary k, unary j, unary m),
    (T, fieldEncoding E x, answerBits E a), (U, fieldEncoding E y, answerBits E b))

@[simp] theorem explicitDecode_ty {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (π : F ≃ F) (T : Ty) (x : Coord m → F) :
    (ExplicitSeed.decode π T x).ty = T := by cases T <;> rfl

theorem parser_for_type {k m : ℕ} (E : BinField k) (hk : 0 < k)
    (π : E.carrier ≃ E.carrier) (T : Ty) (x : Coord m → E.carrier)
    (a : Answer E.carrier m 1) (ha : (ExplicitSeed.decode π T x).fmtOk a = true) :
    PauliAnswerProgram.parser (T, unary m, unary k, unary 1, answerBits E a) =
      (true, answerRows E a) := by
  simpa using parser_answerBits E hk (ExplicitSeed.decode π T x) a ha

@[simp] theorem route_encodedInput {k m : ℕ} (E : BinField k) (j : ℕ) (T U : Ty)
    (x y : Coord m → E.carrier) (a b : Answer E.carrier m 1) :
    route (encodedInput E j T U x y a b) = PauliBranchProgram.route T U := rfl

theorem leftParser_encodedInput {k m : ℕ} (E : BinField k) (hk : 0 < k) (j : ℕ)
    (π : E.carrier ≃ E.carrier) (T U : Ty) (x y : Coord m → E.carrier)
    (a b : Answer E.carrier m 1)
    (ha : (ExplicitSeed.decode π T x).fmtOk a = true)
    (hb : (ExplicitSeed.decode π U y).fmtOk b = true) :
    (leftParser (encodedInput E j T U x y a b)).1 = true := by
  have hpa := parser_for_type E hk π T x a ha
  have hpb := parser_for_type E hk π U y b hb
  cases hs : (PauliBranchProgram.route T U).2.1 <;>
    simp [leftParser, leftBits, left, oriented, PauliBranchProgram.orientProg_apply,
      encodedInput, endpoints, dim, width, params, route, endpointTypes, hs, hpa, hpb]

theorem rightParser_encodedInput {k m : ℕ} (E : BinField k) (hk : 0 < k) (j : ℕ)
    (π : E.carrier ≃ E.carrier) (T U : Ty) (x y : Coord m → E.carrier)
    (a b : Answer E.carrier m 1)
    (ha : (ExplicitSeed.decode π T x).fmtOk a = true)
    (hb : (ExplicitSeed.decode π U y).fmtOk b = true) :
    (rightParser (encodedInput E j T U x y a b)).1 = true := by
  have hpa := parser_for_type E hk π T x a ha
  have hpb := parser_for_type E hk π U y b hb
  cases hs : (PauliBranchProgram.route T U).2.1 <;>
    simp [rightParser, rightBits, right, oriented, PauliBranchProgram.orientProg_apply,
      encodedInput, endpoints, dim, width, params, route, endpointTypes, hs, hpa, hpb]

theorem program_of_formatted {k m : ℕ} (E : BinField k) (hk : 0 < k) (j : ℕ)
    (π : E.carrier ≃ E.carrier) (T U : Ty) (x y : Coord m → E.carrier)
    (a b : Answer E.carrier m 1)
    (ha : (ExplicitSeed.decode π T x).fmtOk a = true)
    (hb : (ExplicitSeed.decode π U y).fmtOk b = true) :
    let input := encodedInput E j T U x y a b
    program input = [consistency input, axisCheck input, diagonalCheck input,
      tableCheck input, pairCheck input, probeCheck input, magicCheck input,
      magicProbeCheck input].getD (PauliBranchProgram.route T U).1 true := by
  dsimp only
  rw [program_apply, leftParser_encodedInput E hk j π T U x y a b ha hb,
    rightParser_encodedInput E hk j π T U x y a b ha hb, route_encodedInput]
  simp only [Bool.true_and]

theorem explicitDecode_format_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (π : F ≃ F) (T : Ty) (x y : Coord m → F) (a : Answer F m d) :
    (ExplicitSeed.decode π T x).fmtOk a = (ExplicitSeed.decode π T y).fmtOk a := by
  cases T <;> cases a <;> rfl

theorem program_same_type {k m : ℕ} (E : BinField k) (hk : 0 < k) (j : ℕ)
    (π : E.carrier ≃ E.carrier) (T : Ty) (x y : Coord m → E.carrier)
    (a b : Answer E.carrier m 1)
    (ha : (ExplicitSeed.decode π T x).fmtOk a = true)
    (hb : (ExplicitSeed.decode π T y).fmtOk b = true) :
    program (encodedInput E j T T x y a b) = decide (a = b) := by
  rw [program_of_formatted E hk j π T T x y a b ha hb]
  have hb' : (ExplicitSeed.decode π T x).fmtOk b = true := by
    rwa [explicitDecode_format_eq π T x y]
  simp only [PauliBranchProgram.route, ↓reduceIte, List.getD_cons_zero]
  simp only [consistency, ap₂_apply, ArrayProg.eqBits_apply, leftBits, rightBits,
    left, right, oriented, comp_apply, pair_apply, fst_apply, snd_apply,
    route, endpointTypes, PauliBranchProgram.routeProg_apply, PauliBranchProgram.route, ↓reduceIte,
    PauliBranchProgram.orientProg_apply, endpoints, encodedInput]
  apply Bool.eq_iff_iff.mpr
  simpa using
    answerBits_injective_of_format E hk (ExplicitSeed.decode π T x) a b ha hb'

theorem seed_fieldEncoding {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier) :
    Introspection.PauliStageProgram.seed (fieldEncoding E x) = E.toBits (x .seed) := rfl

theorem direction_fieldEncoding {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier) :
    Introspection.PauliStageProgram.direction (fieldEncoding E x) =
      E.vecBits (fun i => x (.direction i)) := rfl

theorem program_axis (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (W : Bas)
    (x y : Coord (2 ^ j) → (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) (f : LIDT.LinePoly (shoupBinField k hk).carrier 1) :
    program (encodedInput (shoupBinField k hk) j (.point W) (.aline W) x y (.val a) (.apoly f)) =
      lowDeg (fun i => y (.point W i))
        (Pi.single (LIDT.CL.chi hm (ExplicitSeed.seedPermutation (shoupBinField k hk) (y .seed))) 1)
        (fun i => x (.point W i)) f a := by
  have hpa := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.point W) x (.val a) rfl
  have hpb := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.aline W) y (.apoly f) rfl
  rw [program_of_formatted (shoupBinField k hk) hk j (Equiv.refl _)
    (.point W) (.aline W) x y (.val a) (.apoly f) rfl rfl]
  have hr : PauliBranchProgram.route (.point W) (.aline W) =
      (1, false, PauliBranchProgram.basisIndex W, 0) := by
    simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute]
  rw [hr]
  change axisCheck _ = _
  simp only [axisCheck, comp_apply, pair_apply, width, params, origin, point, axis,
    leftValue, leftRows, rightRows, leftParser, rightParser, leftBits, rightBits,
    leftFields, rightFields, left, right, oriented, basis, route, endpointTypes,
    endpoints, encodedInput, fst_apply, snd_apply, dim, const_apply,
    PauliBranchProgram.routeProg_apply, hr, PauliBranchProgram.orientProg_apply,
    Bool.false_eq_true, ↓reduceIte, hpa, hpb, nthD_apply,
    PauliAnswerProgram.answerRows, List.getD_cons_zero,
    selectedPoint_fieldEncoding, seed_fieldEncoding, axisDirectionProg_legacy k hk j hj hm,
    lineCheckProg_eq_lowDeg k hk]

theorem program_diagonal (k : ℕ) (hk : 1 ≤ k) (j m : ℕ) (W : Bas)
    (x y : Coord m → (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) (f : LIDT.LinePoly (shoupBinField k hk).carrier (m * 1)) :
    program (encodedInput (shoupBinField k hk) j (.point W) (.dline W) x y (.val a) (.dpoly f)) =
      lowDeg (fun i => y (.point W i)) (fun i => y (.direction i))
        (fun i => x (.point W i)) f a := by
  have hpa := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.point W) x (.val a) rfl
  have hpb := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.dline W) y (.dpoly f) rfl
  rw [program_of_formatted (shoupBinField k hk) hk j (Equiv.refl _)
    (.point W) (.dline W) x y (.val a) (.dpoly f) rfl rfl]
  have hr : PauliBranchProgram.route (.point W) (.dline W) =
      (2, false, PauliBranchProgram.basisIndex W, 0) := by
    simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute]
  rw [hr]
  change diagonalCheck _ = _
  simp only [diagonalCheck, comp_apply, pair_apply, width, params, origin, point,
    leftValue, leftRows, rightRows, leftParser, rightParser, leftBits, rightBits,
    leftFields, rightFields, left, right, oriented, basis, route, endpointTypes,
    endpoints, encodedInput, fst_apply, snd_apply, dim, const_apply,
    PauliBranchProgram.routeProg_apply, hr, PauliBranchProgram.orientProg_apply,
    Bool.false_eq_true, ↓reduceIte, hpa, hpb, nthD_apply,
    PauliAnswerProgram.answerRows, List.getD_cons_zero,
    selectedPoint_fieldEncoding, direction_fieldEncoding, lineCheckProg_eq_lowDeg k hk]

theorem program_table (k : ℕ) (hk : 1 ≤ k) (j m : ℕ) (W : Bas)
    (x y : Coord m → (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) (h : (Fin m → Bool) → (shoupBinField k hk).carrier) :
    program (encodedInput (shoupBinField k hk) j (.point W) (.pauli W) x y (.val a) (.pauliAns h)) =
      decide (MvPolynomial.eval (fun i => x (.point W i)) (ldEnc h) = a) := by
  have hpa := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.point W) x (.val a) rfl
  have hpb := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.pauli W) y (.pauliAns h) rfl
  rw [program_of_formatted (shoupBinField k hk) hk j (Equiv.refl _)
    (.point W) (.pauli W) x y (.val a) (.pauliAns h) rfl rfl]
  have hr : PauliBranchProgram.route (.point W) (.pauli W) =
      (3, false, PauliBranchProgram.basisIndex W, 0) := by
    simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute]
  rw [hr]
  change tableCheck _ = _
  simp only [tableCheck, comp_apply, pair_apply, width, params, point,
    leftValue, leftRows, rightRows, leftParser, rightParser, leftBits, rightBits,
    leftFields, left, right, oriented, basis, route, endpointTypes,
    endpoints, encodedInput, fst_apply, snd_apply, dim, const_apply,
    PauliBranchProgram.routeProg_apply, hr, PauliBranchProgram.orientProg_apply,
    Bool.false_eq_true, ↓reduceIte, hpa, hpb, nthD_apply,
    PauliAnswerProgram.answerRows, List.getD_cons_zero, selectedPoint_fieldEncoding]
  exact fullAnswerCheckProg_correct k hk (fun i => x (.point W i)) h a

theorem bit_ne_zero (b : ZMod 2) : bit b = decide (b ≠ 0) := by
  revert b
  decide

theorem boolEq_bits (a b : ZMod 2) : boolEq (bit a, bit b) = decide (a = b) := by
  revert a b
  decide

theorem program_pair (k : ℕ) (hk : 1 ≤ k) (j m : ℕ) (W : Bas)
    (x y : Coord m → (shoupBinField k hk).carrier) (a : ZMod 2) (b : Bas → ZMod 2) :
    program (encodedInput (shoupBinField k hk) j (.pairB W) .pair x y (.bit a) (.bitPair b)) =
      (decide (gam (vectorContent y).omega ≠ 0) || decide (a = b W)) := by
  have hpa := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.pairB W) x (.bit a) rfl
  have hpb := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) .pair y (.bitPair b) rfl
  rw [program_of_formatted (shoupBinField k hk) hk j (Equiv.refl _)
    (.pairB W) .pair x y (.bit a) (.bitPair b) rfl rfl]
  have hr : PauliBranchProgram.route (.pairB W) .pair =
      (4, false, PauliBranchProgram.basisIndex W, 0) := by
    simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute]
  rw [hr]
  change pairCheck _ = _
  simp only [pairCheck, ap₂_apply, comp_apply, pair_apply, width, params, gamma,
    leftBit, bitAt, leftRows, rightRows, leftParser, rightParser, leftBits, rightBits,
    rightFields, left, right, oriented, basis, route, endpointTypes,
    endpoints, encodedInput, fst_apply, snd_apply, dim, const_apply,
    PauliBranchProgram.routeProg_apply, hr, PauliBranchProgram.orientProg_apply,
    Bool.false_eq_true, ↓reduceIte, hpa, hpb, nthD_apply, SAT.ArrayProg.getD_apply,
    PauliAnswerProgram.answerRows, List.getD_cons_zero, zip_apply,
    gammaProg_fieldEncoding k hk]
  cases W <;> simp only [PauliBranchProgram.basisIndex, List.getD_cons_zero,
    List.getD_cons_succ, boolEq_bits, boolOr, finiteFunction_apply]
  all_goals rw [bit_ne_zero]

theorem program_probe (k : ℕ) (hk : 1 ≤ k) (j m : ℕ) (W : Bas)
    (x y : Coord m → (shoupBinField k hk).carrier) (a : (shoupBinField k hk).carrier)
    (b : ZMod 2) :
    program (encodedInput (shoupBinField k hk) j (.point W) (.pairB W) x y (.val a) (.bit b)) =
      (decide (gam (vectorContent y).omega ≠ 0) || decide (prb a (y (.scalar W)) = b)) := by
  have hpa := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.point W) x (.val a) rfl
  have hpb := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.pairB W) y (.bit b) rfl
  rw [program_of_formatted (shoupBinField k hk) hk j (Equiv.refl _)
    (.point W) (.pairB W) x y (.val a) (.bit b) rfl rfl]
  have hr : PauliBranchProgram.route (.point W) (.pairB W) =
      (5, false, PauliBranchProgram.basisIndex W, 0) := by
    simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute]
  rw [hr]
  change probeCheck _ = _
  simp only [probeCheck, ap₂_apply, comp_apply, pair_apply, width, params, gamma, probe, scalar,
    leftValue, rightBit, bitAt, leftRows, rightRows, leftParser, rightParser, leftBits, rightBits,
    rightFields, left, right, oriented, basis, route, endpointTypes,
    endpoints, encodedInput, fst_apply, snd_apply, dim, const_apply,
    PauliBranchProgram.routeProg_apply, hr, PauliBranchProgram.orientProg_apply,
    Bool.false_eq_true, ↓reduceIte, hpa, hpb, nthD_apply, SAT.ArrayProg.getD_apply,
    PauliAnswerProgram.answerRows, List.getD_cons_zero, zip_apply,
    gammaProg_fieldEncoding k hk, selectedScalar_fieldEncoding,
    probeProg_eq_prb k hk, boolEq_bits, boolOr, finiteFunction_apply]
  rw [bit_ne_zero]

theorem boolNot_bit (a : ZMod 2) : boolNot (bit a) = decide (a = 0) := by
  revert a
  decide

theorem bitAt_ofFn {n : ℕ} (a : Fin n → ZMod 2) (i : Fin n) :
    bitAt (i.val, List.ofFn fun j => [bit (a j)]) = bit (a i) := by
  simp [bitAt, List.getD_eq_getElem?_getD]

theorem parity_bits (a : Fin 3 → ZMod 2) :
    parityProg (bit (a 0), bit (a 1), bit (a 2)) = bit (∑ i, a i) := by
  simp [parityProg, Fin.sum_univ_succ, add_assoc]

theorem program_magic (k : ℕ) (hk : 1 ≤ k) (j m : ℕ)
    (i : Fin LCS.MagicSquare.layout.r) (v : Fin LCS.MagicSquare.layout.s)
    (x y : Coord m → (shoupBinField k hk).carrier) (a : Fin 3 → ZMod 2) (b : ZMod 2) :
    program (encodedInput (shoupBinField k hk) j (.con i) (.var v) x y (.bitTriple a) (.bit b)) =
      (decide (gam (vectorContent y).omega = 0) ||
        (decide (v ∈ LCS.MagicSquare.layout.V i) &&
          decide (∑ z, a z = LCS.MagicSquare.game.b i) &&
            decide (a (LCS.MagicSquare.cellIdx i v) = b))) := by
  have hpa := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.con i) x (.bitTriple a) rfl
  have hpb := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.var v) y (.bit b) rfl
  rw [program_of_formatted (shoupBinField k hk) hk j (Equiv.refl _)
    (.con i) (.var v) x y (.bitTriple a) (.bit b) rfl rfl, PauliBranchProgram.route_con_var]
  change magicCheck _ = _
  simp only [magicCheck, ap₂_apply, comp_apply, pair_apply, width, params, gamma,
    magicMetadata, magicTypes, magicInfo, leftParity, rightBit,
    leftRows, rightRows, leftParser, rightParser, leftBits, rightBits,
    rightFields, left, right, oriented, route, endpointTypes,
    endpoints, encodedInput, fst_apply, snd_apply, dim, const_apply,
    PauliBranchProgram.routeProg_apply, PauliBranchProgram.route_con_var,
    PauliBranchProgram.orientProg_apply, Bool.false_eq_true, ↓reduceIte,
    hpa, hpb, PauliAnswerProgram.answerRows, zip_apply, gammaProg_fieldEncoding k hk,
    finiteFunction_apply, bitAt_ofFn, boolNot_bit]
  simp only [bitAt, comp_apply, nthD_apply, SAT.ArrayProg.getD_apply,
    List.getD_cons_zero, boolEq_bits, boolOr, boolAnd, finiteFunction_apply, Bool.and_assoc]
  simp [parity_bits, boolEq_bits]

theorem program_magicProbe (k : ℕ) (hk : 1 ≤ k) (j m : ℕ) (W : Bas)
    (v : Fin LCS.MagicSquare.layout.s)
    (x y : Coord m → (shoupBinField k hk).carrier) (a : (shoupBinField k hk).carrier) (b : ZMod 2) :
    program (encodedInput (shoupBinField k hk) j (.point W) (.var v) x y (.val a) (.bit b)) =
      (decide (gam (vectorContent y).omega = 0) ||
        (PauliBooleanProgram.probeEligible (.point W, .var v) && decide (prb a (y (.scalar W)) = b))) := by
  have hpa := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.point W) x (.val a) rfl
  have hpb := parser_for_type (shoupBinField k hk) hk (Equiv.refl _) (.var v) y (.bit b) rfl
  rw [program_of_formatted (shoupBinField k hk) hk j (Equiv.refl _)
    (.point W) (.var v) x y (.val a) (.bit b) rfl rfl]
  have hr : PauliBranchProgram.route (.point W) (.var v) =
      (7, false, PauliBranchProgram.basisIndex W, v.val) := by
    simp [PauliBranchProgram.route, PauliBranchProgram.pairRoute]
  rw [hr]
  change magicProbeCheck _ = _
  simp only [magicProbeCheck, ap₂_apply, comp_apply, pair_apply, width, params, gamma, probe, scalar,
    magicTypes, leftValue, rightBit, bitAt, leftRows, rightRows, leftParser, rightParser,
    leftBits, rightBits, rightFields, left, right, oriented, basis, route, endpointTypes,
    endpoints, encodedInput, fst_apply, snd_apply, dim, const_apply,
    PauliBranchProgram.routeProg_apply, hr, PauliBranchProgram.orientProg_apply,
    Bool.false_eq_true, ↓reduceIte, hpa, hpb, nthD_apply, SAT.ArrayProg.getD_apply,
    PauliAnswerProgram.answerRows, List.getD_cons_zero, zip_apply,
    gammaProg_fieldEncoding k hk, selectedScalar_fieldEncoding, probeProg_eq_prb k hk,
    boolNot_bit, boolEq_bits, boolOr, boolAnd, finiteFunction_apply]

end MIPRE.QLD.PauliBooleanProgram
end

end

/- MIPRE.Background.QLD.PauliBooleanDispatch -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Exact decision equality for every pair of Pauli types

The arithmetic branches are proved individually. The fixed finite type router
then selects a forward branch, its proved reversal, exact consistency, or the
legacy off-graph default. Question contents remain arbitrary throughout.
-/

noncomputable section
namespace MIPRE.QLD.PauliBooleanProgram
open Cost SAT PauliCL LowDegree LIDT LCS.MagicSquare

set_option maxHeartbeats 60000 in
theorem pairTest_unhandled {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {m d : ℕ} [NeZero m] (hm : m ∣ Fintype.card F)
    (x y : Question F m) (a b : Answer F m d) (h : handled x.ty y.ty = false) :
    pairTest hm x y a b = true := by
  fun_cases pairTest hm x y a b <;> simp_all [Question.ty, handled]

set_option maxHeartbeats 60000 in
set_option backward.isDefEq.respectTransparency false in
theorem program_correct_forward (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (T U : Ty)
    (x y : Coord (2 ^ j) → (shoupBinField k hk).carrier)
    (a b : Answer (shoupBinField k hk).carrier (2 ^ j) 1)
    (ha : (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x).fmtOk a = true)
    (hb : (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y).fmtOk b = true)
    (hf : Forward T U) (reverse : Bool) :
    program (encodedInput (shoupBinField k hk) j T U x y a b) =
      (if reverse then
        accepts hm (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y)
          (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x) b a
      else accepts hm (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x)
        (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y) a b) := by
  rcases hf with ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ |
    ⟨W, rfl, rfl⟩ | ⟨W, rfl, rfl⟩ | ⟨i, v, rfl, rfl⟩ | ⟨W, v, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := eq_val_of_fmtOk ha
    obtain ⟨f, rfl⟩ := eq_apoly_of_fmtOk hb
    rw [program_axis k hk j hj hm W x y a f]
    cases reverse <;> cases W <;> simp [accepts, subtests, ExplicitSeed.decode, Question.ty, Question.fmtOk,
      pairTest, ExplicitSeed.contentPermutation, vectorContent, Content.pt]
  · obtain ⟨a, rfl⟩ := eq_val_of_fmtOk ha
    obtain ⟨f, rfl⟩ := eq_dpoly_of_fmtOk hb
    rw [program_diagonal k hk j (2 ^ j) W x y a f]
    cases reverse <;> cases W <;> simp [accepts, subtests, ExplicitSeed.decode, Question.ty, Question.fmtOk,
      pairTest, ExplicitSeed.contentPermutation, vectorContent, Content.pt]
  · obtain ⟨a, rfl⟩ := eq_val_of_fmtOk ha
    obtain ⟨h, rfl⟩ := eq_pauliAns_of_fmtOk hb
    rw [program_table k hk j (2 ^ j) W x y a h]
    cases reverse <;> cases W <;> simp [accepts, subtests, ExplicitSeed.decode, Question.ty, Question.fmtOk,
      pairTest, ExplicitSeed.contentPermutation, vectorContent, Content.pt]
  · obtain ⟨a, rfl⟩ := eq_bit_of_fmtOk_pairB ha
    obtain ⟨b, rfl⟩ := eq_bitPair_of_fmtOk hb
    rw [program_pair k hk j (2 ^ j) W x y a b]
    cases reverse <;> simp [accepts, subtests, ExplicitSeed.decode, Question.ty, Question.fmtOk,
      pairTest, ExplicitSeed.contentPermutation, vectorContent, Content.omega, decide_not]
  · obtain ⟨a, rfl⟩ := eq_val_of_fmtOk ha
    obtain ⟨b, rfl⟩ := eq_bit_of_fmtOk_pairB hb
    rw [program_probe k hk j (2 ^ j) W x y a b]
    cases reverse <;> cases W <;> simp [accepts, subtests, ExplicitSeed.decode, Question.ty, Question.fmtOk,
      pairTest, ExplicitSeed.contentPermutation, vectorContent, Content.pt, Content.omega, Omega.r,
      decide_not]
  · obtain ⟨a, rfl⟩ := eq_bitTriple_of_fmtOk ha
    obtain ⟨b, rfl⟩ := eq_bit_of_fmtOk_var hb
    rw [program_magic k hk j (2 ^ j) i v x y a b]
    cases reverse <;> simp [accepts, subtests, ExplicitSeed.decode, Question.ty, Question.fmtOk,
      pairTest, ExplicitSeed.contentPermutation, vectorContent, Content.omega]
  · obtain ⟨a, rfl⟩ := eq_val_of_fmtOk ha
    obtain ⟨b, rfl⟩ := eq_bit_of_fmtOk_var hb
    rw [program_magicProbe k hk j (2 ^ j) W v x y a b]
    cases reverse <;> cases W <;> simp [accepts, subtests, ExplicitSeed.decode, Question.ty, Question.fmtOk,
      pairTest, ExplicitSeed.contentPermutation, vectorContent, Content.pt, Content.omega,
      probeEligible]

/-- The executable Pauli predicate agrees with the transported QLD interface
on all raw question contents and all canonically encoded formatted answers. -/
theorem program_correct_formatted (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (T U : Ty)
    (x y : Coord (2 ^ j) → (shoupBinField k hk).carrier)
    (a b : Answer (shoupBinField k hk).carrier (2 ^ j) 1)
    (ha : (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x).fmtOk a = true)
    (hb : (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y).fmtOk b = true) :
    program (encodedInput (shoupBinField k hk) j T U x y a b) =
      accepts hm (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x)
        (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y) a b := by
  by_cases hTU : T = U
  · subst U
    rw [program_same_type (shoupBinField k hk) hk j _ T x y a b ha hb]
    simp only [accepts, ha, hb, Bool.true_and, subtests, explicitDecode_ty, ↓reduceIte]
  have h0 : 0 < (PauliBranchProgram.route T U).1 := by
    have hn := (PauliBranchProgram.consistency_iff T U).not.mpr hTU
    omega
  by_cases h8 : (PauliBranchProgram.route T U).1 = 8
  · rw [program_of_formatted (shoupBinField k hk) hk j _ T U x y a b ha hb, h8]
    simp only [List.getD_cons_succ, List.getD_nil, accepts, ha, hb, Bool.true_and,
      subtests, explicitDecode_ty, if_neg hTU]
    symm
    apply pairTest_unhandled
    simpa only [explicitDecode_ty] using route_default_unhandled T U h8
  have hlt : (PauliBranchProgram.route T U).1 < 8 := by
    have hbnd := PauliBranchProgram.route_lt_nine T U
    omega
  rcases forward_or_reverse T U h0 hlt with hf | hf
  · exact program_correct_forward k hk j hj hm T U x y a b ha hb hf false
  · have hs := program_swap_handled
      (encodedInput (shoupBinField k hk) j T U x y a b) h0 hlt
    rw [← hs]
    exact program_correct_forward k hk j hj hm U T y x b a hb ha hf true

end MIPRE.QLD.PauliBooleanProgram
end

end

/- MIPRE.Background.QLD.PauliBooleanRaw -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Exact raw-answer semantics of the executable Pauli predicate -/

noncomputable section
namespace MIPRE.QLD.PauliBooleanProgram
open Cost Cost.PolyTimeFun SAT PauliCL PauliAnswerProgram

/-- Acceptance forces the exact answer format at both original endpoints,
regardless of which orientation the arithmetic router uses. -/
theorem program_formats (input : Input) (h : program input = true) :
    (parser (input.2.1.1, input.1.2.2, input.1.1, unary 1, input.2.1.2.2)).1 = true ∧
    (parser (input.2.2.1, input.1.2.2, input.1.1, unary 1, input.2.2.2.2)).1 = true := by
  rw [program_apply, Bool.and_eq_true, Bool.and_eq_true] at h
  have hp := h.1
  cases ho : (route input).2.1 <;>
    simp only [leftParser, rightParser, left, right, oriented,
      leftBits, rightBits, dim, width, params, endpoints,
      comp_apply, pair_apply, fst_apply, snd_apply, const_apply,
      ho] at hp
  · exact hp
  · exact hp.symm

set_option backward.isDefEq.respectTransparency false in
theorem program_raw_correct_valid (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (T U : Ty)
    (x y : Coord (2 ^ j) → (shoupBinField k hk).carrier) (a b : BitStr)
    (ha : (parser (T, unary (2 ^ j), unary k, unary 1, a)).1 = true)
    (hb : (parser (U, unary (2 ^ j), unary k, unary 1, b)).1 = true) :
    program ((unary k, unary j, unary (2 ^ j)),
      (T, fieldEncoding (shoupBinField k hk) x, a),
      (U, fieldEncoding (shoupBinField k hk) y, b)) =
      accepts hm (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x)
        (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 U b) := by
  have hfa := decodeBits_format (d := 1) (shoupBinField k hk)
    (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x) a
  have hfb := decodeBits_format (d := 1) (shoupBinField k hk)
    (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y) b
  simp only [explicitDecode_ty] at hfa hfb
  have he := program_correct_formatted k hk j hj hm T U x y
    (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
    (decodeBits (shoupBinField k hk) (2 ^ j) 1 U b) hfa hfb
  simpa only [encodedInput, answerBits_decodeBits k hk _ _ T a ha,
    answerBits_decodeBits k hk _ _ U b hb] using he

/-- The whole raw predicate: exact parsing followed by the QLD predicate on
the uniquely decoded semantic answers. Malformed payloads are rejected. -/
theorem program_raw_iff (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier) (T U : Ty)
    (x y : Coord (2 ^ j) → (shoupBinField k hk).carrier) (a b : BitStr) :
    program ((unary k, unary j, unary (2 ^ j)),
      (T, fieldEncoding (shoupBinField k hk) x, a),
      (U, fieldEncoding (shoupBinField k hk) y, b)) = true ↔
      (parser (T, unary (2 ^ j), unary k, unary 1, a)).1 = true ∧
      (parser (U, unary (2 ^ j), unary k, unary 1, b)).1 = true ∧
      accepts hm (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x)
        (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 U b) = true := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := program_formats _ h
    exact ⟨ha, hb, (program_raw_correct_valid k hk j hj hm T U x y a b ha hb).symm.trans h⟩
  · rintro ⟨ha, hb, h⟩
    exact (program_raw_correct_valid k hk j hj hm T U x y a b ha hb).trans h

end MIPRE.QLD.PauliBooleanProgram
end

end

/- MIPRE.Background.QLD.PauliBinaryInterface -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Raw Pauli programs for the final introspection compiler -/

noncomputable section
namespace MIPRE.QLD.PauliBinaryProgram
open Cost Cost.PolyTimeFun SAT PauliCL PauliAnswerProgram
  Introspection.PauliStageProgram

/-- Exact answer format at one raw typed endpoint. -/
def endpointValid : PolyTimeFun (Parameters × Payload) Bool :=
  fst.comp (parser.comp ((fst.comp snd).pair
    ((snd.comp (snd.comp fst)).pair ((fst.comp fst).pair
      ((const (unary 1)).pair (snd.comp (snd.comp snd)))))))

theorem endpointValid_apply (k j m : Unary) (T : Ty) (q a : BitStr) :
    endpointValid ((k, j, m), T, q, a) = (parser (T, m, k, unary 1, a)).1 := rfl

/-- Full X/Z outcomes use exactly the same parameters as the query compiler. -/
def fullAnswer : PolyTimeFun (Parameters × BitStr) (Bool × BitStr) :=
  PauliFullAnswerProgram.program.comp
    ((snd.comp (snd.comp fst)).pair ((fst.comp fst).pair snd))

theorem fullAnswer_apply (k j m : Unary) (a : BitStr) :
    fullAnswer ((k, j, m), a) = PauliFullAnswerProgram.program (m, k, a) := rfl

def questionOfBits (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (T : Ty) (q : BitStr) : Question (shoupBinField k hk).carrier (2 ^ j) :=
  ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T
    ((binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd)).symm
      (CL.ofBits ((3 * 2 ^ j + 3) * k) q))

/-- On every full-length question payload, the actual raw program is exactly
the QLD acceptance relation after the proved basis and answer decoders. -/
theorem program_ofBits_iff (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (hj : j ≤ k) (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (T U : Ty) (q r a b : BitStr)
    (hq : q.length = (3 * 2 ^ j + 3) * k)
    (hr : r.length = (3 * 2 ^ j + 3) * k) :
    program ((unary k, unary j, unary (2 ^ j)), (T, q, a), (U, r, b)) = true ↔
      endpointValid ((unary k, unary j, unary (2 ^ j)), T, q, a) = true ∧
      endpointValid ((unary k, unary j, unary (2 ^ j)), U, r, b) = true ∧
      accepts hm (questionOfBits k hk hodd j T q) (questionOfBits k hk hodd j U r)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 T a)
        (decodeBits (shoupBinField k hk) (2 ^ j) 1 U b) = true := by
  simp only [program, comp_apply, booleanInput, endpointProg, pair_apply,
    fst_apply, snd_apply, fieldsProg_ofBits k hk hodd _ _ q hq,
    fieldsProg_ofBits k hk hodd _ _ r hr, endpointValid_apply, questionOfBits]
  exact PauliBooleanProgram.program_raw_iff k hk j hj hm T U _ _ a b

theorem program_canonical (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (hj : j ≤ k) (hm : 2 ^ j ∣ Fintype.card (shoupBinField k hk).carrier)
    (T U : Ty) (x y : Coord (2 ^ j) → (shoupBinField k hk).carrier)
    (a b : Answer (shoupBinField k hk).carrier (2 ^ j) 1)
    (ha : (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x).fmtOk a = true)
    (hb : (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y).fmtOk b = true) :
    program ((unary k, unary j, unary (2 ^ j)),
      (T, CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x),
        answerBits (shoupBinField k hk) a),
      (U, CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) y),
        answerBits (shoupBinField k hk) b)) =
      accepts hm (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) T x)
        (ExplicitSeed.decode (ExplicitSeed.seedPermutation (shoupBinField k hk)) U y) a b := by
  rw [program, comp_apply, booleanInput_correct k hk hodd]
  exact PauliBooleanProgram.program_correct_formatted k hk j hj hm T U x y a b ha hb

end MIPRE.QLD.PauliBinaryProgram
end

end


