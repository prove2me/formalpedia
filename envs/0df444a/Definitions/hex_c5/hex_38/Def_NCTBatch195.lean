-- Prove2me | Definitions.hex_c5.hex_38.Def_NCTBatch195
-- name    : NCTBatch195
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:42:09.780305+00:00
-- url     : https://prove2.me/theorems/c5387c7a-f3a2-59c0-9b93-a61de4ea47d6
-- title:
--   Padded line measurements and conjugation by the swap
-- statement:
--   A combining map reconstructs the relevant part of a line answer. The conjugation identities compare the padded measurements with the exact Pauli measurements on the extracted register.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/PaddedLines.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.Combine, MIPRE.Background.QLD.SwapMeasure.

import Definitions.hex_13.hex_c5.Def_NCTBatch186
import Definitions.hex_97.hex_c7.Def_NCTBatch166

/- MIPRE.Background.QLD.Combine -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The combining map and the padded line measurement

Blueprint `lem:qld-padded-lines`, the definitional half. The pairs-of-lines stage measures a *pair*
of line polynomials, one per basis; the low-degree test over the padded space
`F_q^{4m}` wants a *single* polynomial on a single padded line. The bridge is the paper's combining
map: on the padded point `u = (x, z, alpha, beta, w)` the combined polynomial takes the value

  `alpha * f_X(x) + beta * f_Z(z)`.

Three things have to be said about it, and this file says them.

* **It is a polynomial of degree at most `md + 1` on the padded line.** Restricted to the padded
  line the two evaluations become evaluations of `f_X` and `f_Z` at *affine* functions of the padded
  parameter --- which is exactly Property 2 of `lem:qld-sublines`, made quantitative --- and the
  factors `alpha` and `beta` are affine in it too. So the whole thing is a product of an affine
  polynomial with a degree-`md` one, and `combine` is that polynomial, built through Mathlib's
  `Polynomial` and truncated back to a coefficient vector.
* **On an axis-parallel padded line the degree drops to `d`.** The padded direction is a single
  coordinate, and the case distinction is the one `padCase` already makes: in the `X` and `Z` blocks
  `alpha` and `beta` are constant along the line, so the degree is that of `f_X` and `f_Z`; at
  `alpha`, `beta` or a dummy coordinate *both* blocks are constant along the line, so the combined
  polynomial is affine. The first case needs `f_X` and `f_Z` to have degree `d`, which is
  `lem:qld-axis-degree`; the second needs only `d >= 1`.
* **The measurement.** `padLineMats` is the paper's `Q-hat^l`: the conditional average, over the
  fresh randomness the subline construction draws, of the pasted line measurement
  `T^{l_X,l_Z}`, coarse-grained by the combining map. It is a POVM in a player's algebra of the
  expanded model.

What is *not* here is the consistency bound `delta_combine`; see the blueprint.

## In a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). Only the measurement changes:
the pasted line measurement (`MIPRE/Background/QLD/Lines.lean`) is a family of elements of
`Matrix (Anc F m) (Anc F m) R` over a player's ordered `⋆`-algebra `R`, with no combining register
`F × F` (it was inert in every padded measurement), so `padLineMats` is an average of pasted
sandwiches there. Completeness is `IsPVMIn.sum_conj'` and nonnegativity is the Gram form
`IsPVMIn.conj_eq_gram` of a sandwich, averaged with nonnegative real weights (`real_smul_nonneg`);
the name `posSemidef_*` is kept for these nonnegativity statements. The combinatorics of the
combining map is unchanged.

## The affine data, and why the whole geometry is in `xBlk_dir_sub`

The one calculation behind the affine substitutions is this. Moving along the padded line moves the
`X` block by `tau * xBlk(dir)`, and `xBlk_dir_sub` says that block is *either* the `X` subline's own
direction *or* zero. In the first case the parameter on the subline moves by exactly `tau`, in the
second it does not move at all --- so in both cases it is `p0 + c * tau` with `c` one or zero, and
`subAff` is that pair. Nothing else about the construction is used.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LIDT.CL
open scoped Kronecker ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

/-! ## Affine maps of the line parameter -/

section Aff

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- An affine map `t |-> a.1 + a.2 * t` of the line parameter, as the pair of its coefficients. -/
def affEval (a : F × F) (t : F) : F := a.1 + a.2 * t

theorem affEval_of_snd_eq_zero {a : F × F} (h : a.2 = 0) (t : F) : affEval a t = a.1 := by
  rw [affEval, h, zero_mul, add_zero]

/-- The degree-one polynomial an affine map is. -/
def affPoly (a : F × F) : Polynomial F := Polynomial.C a.1 + Polynomial.C a.2 * Polynomial.X

theorem eval_affPoly (a : F × F) (t : F) : (affPoly a).eval t = affEval a t := by
  rw [affPoly, affEval, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

theorem natDegree_affPoly_le (a : F × F) : (affPoly a).natDegree ≤ 1 := by
  rw [affPoly]
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  rw [max_le_iff]
  exact ⟨le_trans (le_of_eq (Polynomial.natDegree_C a.1)) (Nat.zero_le 1),
    le_trans (Polynomial.natDegree_C_mul_le a.2 Polynomial.X)
      (le_of_eq Polynomial.natDegree_X)⟩

/-- A constant affine map is a constant polynomial. -/
theorem affPoly_of_snd_eq_zero {a : F × F} (h : a.2 = 0) : affPoly a = Polynomial.C a.1 := by
  rw [affPoly, h, map_zero, zero_mul, add_zero]

theorem natDegree_affPoly_eq_zero {a : F × F} (h : a.2 = 0) : (affPoly a).natDegree = 0 := by
  rw [affPoly_of_snd_eq_zero h, Polynomial.natDegree_C]

/-! ## Coefficient vectors and polynomials, the other way

`toPoly` (in `Lines.lean`) reads a coefficient vector as a polynomial; `ofPoly` truncates a
polynomial to a coefficient vector, and agrees with it in value as soon as the degree fits. -/

/-- The coefficient vector of degree at most `n` a polynomial truncates to. -/
def ofPoly (n : ℕ) (p : Polynomial F) : LinePoly F n := fun i => p.coeff (i : ℕ)

theorem eval_ofPoly {p : Polynomial F} (hp : p.natDegree ≤ n) (t : F) :
    LinePoly.eval (ofPoly n p) t = p.eval t := by
  rw [LinePoly.eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * t ^ i) (n + 1)]
  rfl

/-- **Degree at most `k`**, as a predicate on coefficient vectors: everything above `k` vanishes.
The answer alphabet is `LinePoly F (m d)` throughout, so a sharper degree bound on an
axis-parallel line is a property of the vector rather than a change of type. -/
def DegLE (f : LinePoly F n) (k : ℕ) : Prop := ∀ i : Fin (n + 1), k < (i : ℕ) → f i = 0

theorem DegLE.mono {f : LinePoly F n} {k k' : ℕ} (h : DegLE f k) (hk : k ≤ k') :
    DegLE f k' := fun i hi => h i (lt_of_le_of_lt hk hi)

theorem degLE_ofPoly {k : ℕ} {p : Polynomial F} (h : p.natDegree ≤ k) : DegLE (ofPoly n p) k :=
  fun _i hi => Polynomial.natDegree_le_iff_coeff_eq_zero.mp h _ hi

theorem natDegree_toPoly_le_of_degLE {f : LinePoly F n} {k : ℕ} (h : DegLE f k) :
    (toPoly f).natDegree ≤ k := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  by_cases hNn : N < n + 1
  · rw [show N = ((⟨N, hNn⟩ : Fin (n + 1)) : ℕ) from rfl, coeff_toPoly]
    exact h ⟨N, hNn⟩ hN
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_toPoly_le f) (by omega))

/-! ## The combining map -/

/-- The polynomial `alpha(t) f_X(x(t)) + beta(t) f_Z(z(t))` with all four substitutions affine. -/
def combinePoly (aAff bAff xAff zAff : F × F) (fX fZ : LinePoly F n) : Polynomial F :=
  affPoly aAff * (toPoly fX).comp (affPoly xAff)
    + affPoly bAff * (toPoly fZ).comp (affPoly zAff)

theorem natDegree_comp_affPoly_le {k : ℕ} (a : F × F) {f : LinePoly F n}
    (hf : (toPoly f).natDegree ≤ k) : ((toPoly f).comp (affPoly a)).natDegree ≤ k :=
  le_trans Polynomial.natDegree_comp_le
    (le_trans (Nat.mul_le_mul hf (natDegree_affPoly_le a)) (le_of_eq (mul_one k)))

theorem natDegree_combinePoly_le (aAff bAff xAff zAff : F × F) (fX fZ : LinePoly F n) :
    (combinePoly aAff bAff xAff zAff fX fZ).natDegree ≤ n + 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  rw [max_le_iff]
  constructor
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    exact le_trans (Nat.add_le_add (natDegree_affPoly_le aAff)
      (natDegree_comp_affPoly_le xAff (natDegree_toPoly_le fX))) (by omega)
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    exact le_trans (Nat.add_le_add (natDegree_affPoly_le bAff)
      (natDegree_comp_affPoly_le zAff (natDegree_toPoly_le fZ))) (by omega)

/-- **The combining map.** The four affine maps are, in order: `alpha` and `beta` along the padded
line, and the parameter of the `X` and `Z` blocks on their sublines. -/
def combine (aAff bAff xAff zAff : F × F) (fX fZ : LinePoly F n) : LinePoly F (n + 1) :=
  ofPoly (n + 1) (combinePoly aAff bAff xAff zAff fX fZ)

/-- **The defining property of the combining map**: at the padded parameter `t` its value is
`alpha(t) f_X(x(t)) + beta(t) f_Z(z(t))`. -/
theorem eval_combine (aAff bAff xAff zAff : F × F) (fX fZ : LinePoly F n) (t : F) :
    LinePoly.eval (combine aAff bAff xAff zAff fX fZ) t
      = affEval aAff t * LinePoly.eval fX (affEval xAff t)
        + affEval bAff t * LinePoly.eval fZ (affEval zAff t) := by
  rw [combine, eval_ofPoly (natDegree_combinePoly_le aAff bAff xAff zAff fX fZ), combinePoly,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_comp, eval_affPoly, eval_affPoly, eval_affPoly, eval_affPoly, eval_toPoly,
    eval_toPoly]

/-- **When both blocks are constant along the padded line the combined polynomial is affine.** This
is the case of a padded direction in the `alpha`, `beta` or dummy block. -/
theorem degLE_combine_of_blocks_const {aAff bAff xAff zAff : F × F} (fX fZ : LinePoly F n)
    (hx : xAff.2 = 0) (hz : zAff.2 = 0) :
    DegLE (combine aAff bAff xAff zAff fX fZ) 1 := by
  refine degLE_ofPoly (le_trans (Polynomial.natDegree_add_le _ _) ?_)
  rw [max_le_iff]
  have hcomp : ∀ (a : F × F) (f : LinePoly F n), a.2 = 0 →
      ((toPoly f).comp (affPoly a)).natDegree = 0 := fun a f ha => by
    rw [affPoly_of_snd_eq_zero ha, Polynomial.comp_C, Polynomial.natDegree_C]
  constructor
  · exact le_trans Polynomial.natDegree_mul_le
      (le_trans (Nat.add_le_add (natDegree_affPoly_le aAff)
        (le_of_eq (hcomp xAff fX hx))) (by omega))
  · exact le_trans Polynomial.natDegree_mul_le
      (le_trans (Nat.add_le_add (natDegree_affPoly_le bAff)
        (le_of_eq (hcomp zAff fZ hz))) (by omega))

/-- **When `alpha` and `beta` are constant along the padded line the combined polynomial inherits
the degree of the two inputs.** This is the case of a padded direction in the `X` or `Z` block. -/
theorem degLE_combine_of_ab_const {aAff bAff xAff zAff : F × F} {fX fZ : LinePoly F n} {k : ℕ}
    (ha : aAff.2 = 0) (hb : bAff.2 = 0) (hX : DegLE fX k) (hZ : DegLE fZ k) :
    DegLE (combine aAff bAff xAff zAff fX fZ) k := by
  refine degLE_ofPoly (le_trans (Polynomial.natDegree_add_le _ _) ?_)
  rw [max_le_iff]
  constructor
  · exact le_trans Polynomial.natDegree_mul_le
      (le_trans (Nat.add_le_add (le_of_eq (natDegree_affPoly_eq_zero ha))
        (natDegree_comp_affPoly_le xAff (natDegree_toPoly_le_of_degLE hX))) (by omega))
  · exact le_trans Polynomial.natDegree_mul_le
      (le_trans (Nat.add_le_add (le_of_eq (natDegree_affPoly_eq_zero hb))
        (natDegree_comp_affPoly_le zAff (natDegree_toPoly_le_of_degLE hZ))) (by omega))

end Aff

/-! ## The affine substitution a subline induces -/

section SubAff

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m : ℕ}
  [NeZero m]

/-- A degenerate line assigns every point the parameter zero. -/
theorem lineParam_dir_zero (u₀ y : Point F m) : CL.lineParam u₀ (0 : Point F m) y = 0 := by
  rw [CL.lineParam, dif_neg]
  exact fun h => h.choose_spec rfl

/-- The base point has parameter zero. -/
theorem lineParam_self (u₀ w : Point F m) : CL.lineParam u₀ w u₀ = 0 := by
  rw [CL.lineParam]
  split
  · rw [sub_self, zero_div]
  · rfl

/-- **The affine substitution the subline's parametrization induces.** The constant term is the
parameter of the unshifted block, and the linear term is `1` exactly when the padded direction moves
the block along a nondegenerate subline. -/
def subAff (W w x : Point F m) : F × F :=
  (CL.lineParam (CL.rep W x) W x, if w = W ∧ W ≠ 0 then 1 else 0)

theorem subAff_snd_of_eq_zero (W x : Point F m) : (subAff W (0 : Point F m) x).2 = 0 := by
  rw [subAff]
  split
  · rename_i h
    exact absurd h.1.symm h.2
  · rfl

/-- **The shifted block lies on the subline at the affine parameter.** -/
theorem on_line_affEval {W w : Point F m} (h : w = W ∨ w = 0) (x : Point F m) (tau : F) :
    x + tau • w = CL.rep W x + affEval (subAff W w x) tau • W := by
  have hx : CL.rep W x + (CL.lineParam (CL.rep W x) W x) • W = x := rep_add_lineParam_smul W x
  have haff : affEval (subAff W w x) tau
      = CL.lineParam (CL.rep W x) W x + (if w = W ∧ W ≠ 0 then 1 else 0) * tau := rfl
  by_cases hc : w = W ∧ W ≠ 0
  · rw [haff, if_pos hc, one_mul, add_smul, ← add_assoc, hx, hc.1]
  · rw [haff, if_neg hc, zero_mul, add_zero, hx]
    rcases h with h | h
    · rw [h, show W = 0 from by by_contra hW; exact hc ⟨h, hW⟩, smul_zero, add_zero]
    · rw [h, smul_zero, add_zero]

/-- **The parameter of the shifted block on the subline is affine in the padded parameter.** -/
theorem lineParam_affEval {W w : Point F m} (h : w = W ∨ w = 0) (x : Point F m) (tau : F) :
    CL.lineParam (CL.rep W x) W (x + tau • w) = affEval (subAff W w x) tau := by
  rw [on_line_affEval h x tau]
  by_cases hW : ∃ j, W j ≠ 0
  · rw [lineParam_add_smul hW, lineParam_self, zero_add]
  · have hW0 : W = 0 := by
      funext j
      by_contra hj
      exact hW ⟨j, hj⟩
    rw [hW0, lineParam_dir_zero, affEval, subAff]
    show (0 : F) = CL.lineParam (CL.rep (0 : Point F m) x) 0 x + _ * tau
    rw [lineParam_dir_zero, zero_add, if_neg (fun hc => hc.2 rfl), zero_mul]

end SubAff

/-! ## The affine data of a padded line and its sublines -/

section Padded

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-- The `alpha` coordinate of a single coordinate vector away from `alpha` vanishes. -/
theorem alph_single_of_ne {j : Fin (4 * m)} (h : j ≠ aIdx m) (c : F) :
    alph (Pi.single j c) = 0 := by
  rw [alph, Pi.single_eq_of_ne (Ne.symm h)]

theorem bet_single_of_ne {j : Fin (4 * m)} (h : j ≠ bIdx m) (c : F) :
    bet (Pi.single j c) = 0 := by
  rw [bet, Pi.single_eq_of_ne (Ne.symm h)]

/-- The direction a data presents does not depend on its point. -/
theorem LPData.dir_congr (hm : m ∣ Fintype.card F) (ty : CL.Ty) {c c' : LPData F m}
    (hs : c.s = c'.s) (hr : c.raw = c'.raw) : c.dir hm ty = c'.dir hm ty := by
  cases ty
  · rw [LPData.dir_point, LPData.dir_point]
  · rw [LPData.dir_aline, LPData.dir_aline, hs]
  · rw [LPData.dir_dline, LPData.dir_dline, hs, hr]

/-- Moving the padded point along the padded line by `tau`. -/
def padShift (hm4 : 4 * m ∣ Fintype.card F) (ty : CL.Ty) (tau : F) (P : LPData F (4 * m)) :
    LPData F (4 * m) := ⟨P.pt + tau • P.dir hm4 ty, P.s, P.raw⟩

@[simp] theorem padShift_pt (hm4 : 4 * m ∣ Fintype.card F) (ty : CL.Ty) (tau : F)
    (P : LPData F (4 * m)) : (padShift hm4 ty tau P).pt = P.pt + tau • P.dir hm4 ty := rfl

@[simp] theorem padShift_s (hm4 : 4 * m ∣ Fintype.card F) (ty : CL.Ty) (tau : F)
    (P : LPData F (4 * m)) : (padShift hm4 ty tau P).s = P.s := rfl

@[simp] theorem padShift_raw (hm4 : 4 * m ∣ Fintype.card F) (ty : CL.Ty) (tau : F)
    (P : LPData F (4 * m)) : (padShift hm4 ty tau P).raw = P.raw := rfl

variable (hm4 : 4 * m ∣ Fintype.card F) (hm : m ∣ Fintype.card F)

/-- **The subline data is unchanged by the padded shift except in its point**, because the seed and
the raw direction it reads are. -/
theorem subX_padShift (ty : CL.Ty) (tau : F) (P : LPData F (4 * m)) (e : F × Point F m) :
    subX hm4 hm (padShift hm4 ty tau P) e
      = { subX hm4 hm P e with pt := xBlk (padShift hm4 ty tau P).pt } := by
  simp only [subX, padShift_s]
  rcases h : padCase (chi hm4 P.s) with i | i | _ | _ <;> rfl

theorem subZ_padShift (ty ty' : CL.Ty) (tau : F) (P : LPData F (4 * m)) (e : F × Point F m) :
    subZ hm4 hm ty' (padShift hm4 ty tau P) e
      = { subZ hm4 hm ty' P e with pt := zBlk (padShift hm4 ty tau P).pt } := by
  simp only [subZ, padShift_s]
  rcases h : padCase (chi hm4 P.s) with i | i | _ | _ <;> cases ty' <;> rfl

theorem subX_padShift_dir (ty ty' : CL.Ty) (tau : F) (P : LPData F (4 * m))
    (e : F × Point F m) :
    (subX hm4 hm (padShift hm4 ty tau P) e).dir hm ty' = (subX hm4 hm P e).dir hm ty' := by
  refine LPData.dir_congr hm ty' ?_ ?_ <;> rw [subX_padShift]

theorem subZ_padShift_dir (ty ty' : CL.Ty) (tau : F) (P : LPData F (4 * m))
    (e : F × Point F m) :
    (subZ hm4 hm ty' (padShift hm4 ty tau P) e).dir hm ty'
      = (subZ hm4 hm ty' P e).dir hm ty' := by
  refine LPData.dir_congr hm ty' ?_ ?_ <;> rw [subZ_padShift]

/-- **The subline's base point is unchanged by the padded shift**, which is where the containment
of `lem:qld-sublines` is used: the block either moves along the subline or does not move. -/
theorem rep_xBlk_padShift (ty : CL.Ty) (tau : F) (P : LPData F (4 * m)) (e : F × Point F m) :
    CL.rep ((subX hm4 hm P e).dir hm ty) (xBlk (padShift hm4 ty tau P).pt)
      = CL.rep ((subX hm4 hm P e).dir hm ty) (xBlk P.pt) := by
  rw [padShift_pt, xBlk_add_smul]
  rcases xBlk_dir_sub hm4 hm ty P e with h | h
  · rw [h, rep_add_smul]
  · rw [h, smul_zero, add_zero]

theorem rep_zBlk_padShift (ty : CL.Ty) (tau : F) (P : LPData F (4 * m)) (e : F × Point F m) :
    CL.rep ((subZ hm4 hm ty P e).dir hm ty) (zBlk (padShift hm4 ty tau P).pt)
      = CL.rep ((subZ hm4 hm ty P e).dir hm ty) (zBlk P.pt) := by
  rw [padShift_pt, zBlk_add_smul]
  rcases zBlk_dir_sub hm4 hm ty P e with h | h
  · rw [h, rep_add_smul]
  · rw [h, smul_zero, add_zero]

/-! ### The four affine maps -/

/-- `alpha` along the padded line. -/
def aAffOf (ty : CL.Ty) (P : LPData F (4 * m)) : F × F := (alph P.pt, alph (P.dir hm4 ty))

/-- `beta` along the padded line. -/
def bAffOf (ty : CL.Ty) (P : LPData F (4 * m)) : F × F := (bet P.pt, bet (P.dir hm4 ty))

/-- The parameter of the `X` block on the `X` subline, along the padded line. -/
def xAffOf (ty : CL.Ty) (P : LPData F (4 * m)) (e : F × Point F m) : F × F :=
  subAff ((subX hm4 hm P e).dir hm ty) (xBlk (P.dir hm4 ty)) (xBlk P.pt)

/-- The parameter of the `Z` block on the `Z` subline, along the padded line. -/
def zAffOf (ty : CL.Ty) (P : LPData F (4 * m)) (e : F × Point F m) : F × F :=
  subAff ((subZ hm4 hm ty P e).dir hm ty) (zBlk (P.dir hm4 ty)) (zBlk P.pt)

theorem affEval_aAffOf (ty : CL.Ty) (P : LPData F (4 * m)) (tau : F) :
    affEval (aAffOf hm4 ty P) tau = alph (padShift hm4 ty tau P).pt := by
  show alph P.pt + alph (P.dir hm4 ty) * tau = alph (P.pt + tau • P.dir hm4 ty)
  rw [alph_add, alph_smul]
  ring

theorem affEval_bAffOf (ty : CL.Ty) (P : LPData F (4 * m)) (tau : F) :
    affEval (bAffOf hm4 ty P) tau = bet (padShift hm4 ty tau P).pt := by
  show bet P.pt + bet (P.dir hm4 ty) * tau = bet (P.pt + tau • P.dir hm4 ty)
  rw [bet_add, bet_smul]
  ring

/-! ### The parameter identity

A line presentation reads the subline data through `ofLPX` / `ofLPZ`; the two hypotheses say it reads
it as the seeded test does --- the base point is the canonical representative of the point in the
direction, and the direction is the one the data presents. Both hold for `aPres` and `dPres` by
`rfl`. -/

theorem aPres_base_eq (W : Bas) (c : Content F m) :
    (aPres hm W).base c = CL.rep ((aPres hm W).dir c) (c.pt W) := rfl

theorem dPres_base_eq (W : Bas) (c : Content F m) :
    (dPres hm W).base c = CL.rep ((dPres hm W).dir c) (c.pt W) := rfl

theorem aPres_dir_ofLPX (D : LPData F m) (u : Point F m) :
    (aPres hm .X).dir (ofLPX D u) = D.dir hm .aline := rfl

theorem aPres_dir_ofLPZ (D : LPData F m) (u : Point F m) :
    (aPres hm .Z).dir (ofLPZ D u) = D.dir hm .aline := rfl

theorem dPres_dir_ofLPX (D : LPData F m) (u : Point F m) :
    (dPres hm .X).dir (ofLPX D u) = D.dir hm .dline := rfl

theorem dPres_dir_ofLPZ (D : LPData F m) (u : Point F m) :
    (dPres hm .Z).dir (ofLPZ D u) = D.dir hm .dline := rfl

/-- **The `X` subline parameter of the shifted point is `xAffOf` at the padded parameter.** -/
theorem param_subX_padShift (ty : CL.Ty) (PX : LinePres F m hm .X)
    (hbase : ∀ c : Content F m, PX.base c = CL.rep (PX.dir c) (c.pt .X))
    (hdir : ∀ (D : LPData F m) (u : Point F m), PX.dir (ofLPX D u) = D.dir hm ty)
    (P : LPData F (4 * m)) (e : F × Point F m) (u : Point F m) (tau : F) :
    PX.param (ofLPX (subX hm4 hm (padShift hm4 ty tau P) e) u)
      = affEval (xAffOf hm4 hm ty P e) tau := by
  rw [LinePres.param, hbase, hdir, subX_padShift_dir]
  show CL.lineParam (CL.rep ((subX hm4 hm P e).dir hm ty)
      (subX hm4 hm (padShift hm4 ty tau P) e).pt)
      ((subX hm4 hm P e).dir hm ty) (subX hm4 hm (padShift hm4 ty tau P) e).pt = _
  rw [subX_pt, rep_xBlk_padShift, padShift_pt, xBlk_add_smul, xAffOf]
  exact lineParam_affEval (xBlk_dir_sub hm4 hm ty P e) (xBlk P.pt) tau

/-- **The `Z` subline parameter of the shifted point is `zAffOf` at the padded parameter.** -/
theorem param_subZ_padShift (ty : CL.Ty) (PZ : LinePres F m hm .Z)
    (hbase : ∀ c : Content F m, PZ.base c = CL.rep (PZ.dir c) (c.pt .Z))
    (hdir : ∀ (D : LPData F m) (u : Point F m), PZ.dir (ofLPZ D u) = D.dir hm ty)
    (P : LPData F (4 * m)) (e : F × Point F m) (u : Point F m) (tau : F) :
    PZ.param (ofLPZ (subZ hm4 hm ty (padShift hm4 ty tau P) e) u)
      = affEval (zAffOf hm4 hm ty P e) tau := by
  rw [LinePres.param, hbase, hdir, subZ_padShift_dir]
  show CL.lineParam (CL.rep ((subZ hm4 hm ty P e).dir hm ty)
      (subZ hm4 hm ty (padShift hm4 ty tau P) e).pt)
      ((subZ hm4 hm ty P e).dir hm ty) (subZ hm4 hm ty (padShift hm4 ty tau P) e).pt = _
  rw [subZ_pt, rep_zBlk_padShift, padShift_pt, zBlk_add_smul, zAffOf]
  exact lineParam_affEval (zBlk_dir_sub hm4 hm ty P e) (zBlk P.pt) tau

/-! ### The padded combining map -/

/-- **The combining map at a padded line and its two sublines.** -/
def padCombine (ty : CL.Ty) (d : ℕ) (P : LPData F (4 * m)) (eX eZ : F × Point F m)
    (q : LinePoly F (m * d) × LinePoly F (m * d)) : LinePoly F (m * d + 1) :=
  combine (aAffOf hm4 ty P) (bAffOf hm4 ty P) (xAffOf hm4 hm ty P eX) (zAffOf hm4 hm ty P eZ)
    q.1 q.2

/-- **The paper's defining property of the combining map**: at the padded parameter `tau` the
combined polynomial takes the value `alpha * f_X(x) + beta * f_Z(z)` at the corresponding point of
the padded line, `x` and `z` being read on their own sublines. -/
theorem eval_padCombine (ty : CL.Ty) (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    (hbaseX : ∀ c : Content F m, PX.base c = CL.rep (PX.dir c) (c.pt .X))
    (hdirX : ∀ (D : LPData F m) (u : Point F m), PX.dir (ofLPX D u) = D.dir hm ty)
    (hbaseZ : ∀ c : Content F m, PZ.base c = CL.rep (PZ.dir c) (c.pt .Z))
    (hdirZ : ∀ (D : LPData F m) (u : Point F m), PZ.dir (ofLPZ D u) = D.dir hm ty)
    (P : LPData F (4 * m)) (eX eZ : F × Point F m)
    (q : LinePoly F (m * d) × LinePoly F (m * d)) (uZ uX : Point F m) (tau : F) :
    LinePoly.eval (padCombine hm4 hm ty d P eX eZ q) tau
      = alph (padShift hm4 ty tau P).pt
          * LinePoly.eval q.1 (PX.param (ofLPX (subX hm4 hm (padShift hm4 ty tau P) eX) uZ))
        + bet (padShift hm4 ty tau P).pt
          * LinePoly.eval q.2 (PZ.param (ofLPZ (subZ hm4 hm ty (padShift hm4 ty tau P) eZ) uX)) := by
  rw [padCombine, eval_combine, affEval_aAffOf, affEval_bAffOf,
    param_subX_padShift hm4 hm ty PX hbaseX hdirX P eX uZ tau,
    param_subZ_padShift hm4 hm ty PZ hbaseZ hdirZ P eZ uX tau]

/-! ### The degree bound on an axis-parallel padded line -/

/-- **On an axis-parallel padded line the combined polynomial has degree at most `d`.** The three
branches are the paper's: a direction in the `X` or the `Z` block leaves `alpha` and `beta` constant,
and a direction at `alpha`, `beta` or a dummy coordinate leaves both blocks constant, which gives
degree at most one. -/
theorem degLE_padCombine_aline (hd : 1 ≤ d) (P : LPData F (4 * m)) (eX eZ : F × Point F m)
    (q : LinePoly F (m * d) × LinePoly F (m * d))
    (hX : DegLE q.1 d) (hZ : DegLE q.2 d) :
    DegLE (padCombine hm4 hm .aline d P eX eZ q) d := by
  have hdir : P.dir hm4 .aline = Pi.single (chi hm4 P.s) 1 := LPData.dir_aline hm4 P
  rcases h : padCase (chi hm4 P.s) with i | i | _ | _
  · -- a direction in the `X` block: `alpha` and `beta` are constant along the line
    refine degLE_combine_of_ab_const ?_ ?_ hX hZ
    · rw [aAffOf, hdir, padCase_eq_xc h]
      exact alph_single_of_ne (xIdx_ne_aIdx i) 1
    · rw [bAffOf, hdir, padCase_eq_xc h]
      exact bet_single_of_ne (xIdx_ne_bIdx i) 1
  · -- a direction in the `Z` block
    refine degLE_combine_of_ab_const ?_ ?_ hX hZ
    · rw [aAffOf, hdir, padCase_eq_zc h]
      exact alph_single_of_ne (zIdx_ne_aIdx i) 1
    · rw [bAffOf, hdir, padCase_eq_zc h]
      exact bet_single_of_ne (zIdx_ne_bIdx i) 1
  all_goals
    -- a direction at `alpha`, `beta` or a dummy coordinate: both blocks are constant
    refine DegLE.mono (degLE_combine_of_blocks_const q.1 q.2 ?_ ?_) hd
    · rw [xAffOf, show xBlk (P.dir hm4 .aline) = (0 : Point F m) from by
        rw [hdir]
        first
          | exact xBlk_single_of_le (le_trans (by omega) (le_of_padCase_ab h)) 1
          | exact xBlk_single_of_le (le_trans (by omega) (le_of_padCase_dum h)) 1]
      exact subAff_snd_of_eq_zero _ _
    · rw [zAffOf, show zBlk (P.dir hm4 .aline) = (0 : Point F m) from by
        rw [hdir]
        first
          | exact zBlk_single_of_ge (le_of_padCase_ab h) 1
          | exact zBlk_single_of_ge (le_of_padCase_dum h) 1]
      exact subAff_snd_of_eq_zero _ _

end Padded

/-! ## The padded line measurement

The paper's `Q-hat^l_f` is the conditional average, over the sublines the construction of
`lem:qld-sublines` draws for the given padded line, of the pasted line measurement
`T^{l_X,l_Z}_{f_X,f_Z}`, coarse-grained by the combining map. Conditioning on the padded line means
averaging over the fresh randomness the construction draws --- a seed and a raw direction per side
--- and nothing else, so the conditional average is a plain uniform average over `SubRand`. -/

section POVM

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [PartialOrder R]
  [StarOrderedRing R] [StarProper R] {hm : m ∣ Fintype.card F}
  {S : Question F m → POVMIn (Answer F m d) R}

/-- **The pasted line measurement is complete**: the inner family sums away against the outer
one's projectivity (`IsPVMIn.sum_conj'`), the outer line measurement being the conjugating one. -/
theorem sum_pasteLine (hS : ∀ q, IsPVMIn (S q).op)
    (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z) (cX cZ : Content F m) :
    ∑ q : LinePoly F (m * d) × LinePoly F (m * d), pasteLine PX PZ d S cX cZ q = 1 :=
  (PZ.isPVM_lineMats d hS cZ).sum_conj' (PX.isPVM_lineMats d hS cX)

/-- **Each element of the pasted line measurement is nonnegative**: a sandwich of projections is
a Gram element `(Z X)⋆ (Z X)` (`IsPVMIn.conj_eq_gram`), nonnegative in the model's order. -/
theorem posSemidef_pasteLine (hS : ∀ q, IsPVMIn (S q).op)
    (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z) (cX cZ : Content F m)
    (q : LinePoly F (m * d) × LinePoly F (m * d)) :
    0 ≤ pasteLine PX PZ d S cX cZ q := by
  rw [pasteLine, (PZ.isPVM_lineMats d hS cZ).conj_eq_gram (PX.isPVM_lineMats d hS cX) q.2 q.1]
  exact star_mul_self_nonneg _

/-- The fresh randomness the subline construction draws: a seed and a raw direction per side. -/
abbrev SubRand (F : Type*) (m : ℕ) := (F × Point F m) × (F × Point F m)

/-- The pair of subline data a padded line and the fresh randomness produce --- the sample the
product form of `lem:qld-pairs-of-lines` is stated over. -/
def subPair (hm4 : 4 * m ∣ Fintype.card F) (hm : m ∣ Fintype.card F) (ty : CL.Ty)
    (P : LPData F (4 * m)) (e : SubRand F m) : LPData F m × LPData F m :=
  (subX hm4 hm P e.1, subZ hm4 hm ty P e.2)

/-- **The padded line measurement `Q-hat^l`**, in the register's matrices over the player's
algebra. Its outcomes are line polynomials of degree at most `md + 1` on the padded line, and on an
axis-parallel padded line `degLE_padCombine_aline` sharpens that to `d`. -/
def padLineMats (hm4 : 4 * m ∣ Fintype.card F) (ty : CL.Ty) (PX : LinePres F m hm .X)
    (PZ : LinePres F m hm .Z) (S : Question F m → POVMIn (Answer F m d) R)
    (P : LPData F (4 * m)) (f : LinePoly F (m * d + 1)) : Matrix (Anc F m) (Anc F m) R :=
  (((Fintype.card (SubRand F m) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ e : SubRand F m,
    ∑ q ∈ univ.filter fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
        padCombine hm4 hm ty d P e.1 e.2 q = f,
      pasteLine PX PZ d S (pairCX (subPair hm4 hm ty P e)) (pairCZ (subPair hm4 hm ty P e)) q

/-- **The padded line measurement is complete.** The fibres of the combining map partition the pairs
of line polynomials, so the outcome sum is the pasted measurement's own. -/
theorem sum_padLineMats (hm4 : 4 * m ∣ Fintype.card F) (ty : CL.Ty) (PX : LinePres F m hm .X)
    (PZ : LinePres F m hm .Z) (hS : ∀ q, IsPVMIn (S q).op) (P : LPData F (4 * m)) :
    ∑ f : LinePoly F (m * d + 1), padLineMats hm4 ty PX PZ S P f = 1 := by
  classical
  have hcard : (Fintype.card (SubRand F m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinner : ∀ e : SubRand F m,
      ∑ f : LinePoly F (m * d + 1),
        ∑ q ∈ univ.filter fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
            padCombine hm4 hm ty d P e.1 e.2 q = f,
          pasteLine PX PZ d S (pairCX (subPair hm4 hm ty P e)) (pairCZ (subPair hm4 hm ty P e)) q
        = 1 := by
    intro e
    rw [← sum_fiber (fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
        padCombine hm4 hm ty d P e.1 e.2 q)
      fun _ q => pasteLine PX PZ d S (pairCX (subPair hm4 hm ty P e))
        (pairCZ (subPair hm4 hm ty P e)) q]
    exact sum_pasteLine hS PX PZ _ _
  simp only [padLineMats]
  rw [← Finset.smul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun e (_ : e ∈ (univ : Finset (SubRand F m))) => hinner e,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    show (((Fintype.card (SubRand F m) : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card (SubRand F m) : ℂ) = 1 by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    one_smul]

/-- **Each outcome of the padded line measurement is nonnegative**: an average of pasted
sandwiches, each a Gram element (`real_smul_nonneg`). -/
theorem posSemidef_padLineMats (hm4 : 4 * m ∣ Fintype.card F) (ty : CL.Ty)
    (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    (hS : ∀ q, IsPVMIn (S q).op) (P : LPData F (4 * m))
    (f : LinePoly F (m * d + 1)) :
    0 ≤ padLineMats hm4 ty PX PZ S P f :=
  real_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun q _ =>
      posSemidef_pasteLine hS PX PZ _ _ q)

/-- **Coarse-graining a fibre sum again**: summing the fibres of `g` over a set of values is summing
over the preimage of that set. -/
theorem sum_filter_fiber {α β N : Type*} [Fintype α] [Fintype β] [DecidableEq β] [AddCommMonoid N]
    (g : α → β) (p : β → Prop) [DecidablePred p] (T : α → N) :
    ∑ b ∈ univ.filter p, ∑ a ∈ univ.filter fun a => g a = b, T a
      = ∑ a ∈ univ.filter fun a => p (g a), T a := by
  classical
  refine Eq.trans (Finset.sum_congr rfl fun b hb => ?_)
    (Finset.sum_fiberwise_of_maps_to (s := univ.filter fun a => p (g a)) (t := univ.filter p)
      (fun a ha => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp ha).2⟩) T)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  rw [Finset.filter_filter]
  refine Finset.filter_congr fun a _ => ?_
  exact ⟨fun h => ⟨by rw [h]; exact (Finset.mem_filter.mp hb).2, h⟩, fun h => h.2⟩

/-- **The padded line measurement, coarse-grained by evaluation at the sampled padded point, is the
pasted line measurement coarse-grained by the combined evaluation.** This is the data-processing step
the paper's proof of `lem:qld-padded-lines` ends with, and it is the form in which
`pairs_of_lines_prod` applies: on the right each side's polynomial is read at the parameter of its
*own* subline, which is the outcome map the product form of the pairs-of-lines lemma bounds. -/
theorem sum_filter_padLineMats (hm4 : 4 * m ∣ Fintype.card F) (ty : CL.Ty)
    (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    (hbaseX : ∀ c : Content F m, PX.base c = CL.rep (PX.dir c) (c.pt .X))
    (hdirX : ∀ (D : LPData F m) (u : Point F m), PX.dir (ofLPX D u) = D.dir hm ty)
    (hbaseZ : ∀ c : Content F m, PZ.base c = CL.rep (PZ.dir c) (c.pt .Z))
    (hdirZ : ∀ (D : LPData F m) (u : Point F m), PZ.dir (ofLPZ D u) = D.dir hm ty)
    (P : LPData F (4 * m)) (tau a : F) :
    ∑ f ∈ univ.filter fun f : LinePoly F (m * d + 1) => LinePoly.eval f tau = a,
        padLineMats hm4 ty PX PZ S P f
      = (((Fintype.card (SubRand F m) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ e : SubRand F m,
          ∑ q ∈ univ.filter fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
              alph (padShift hm4 ty tau P).pt
                    * LinePoly.eval q.1
                        (PX.param (pairCX (subPair hm4 hm ty (padShift hm4 ty tau P) e)))
                  + bet (padShift hm4 ty tau P).pt
                    * LinePoly.eval q.2
                        (PZ.param (pairCZ (subPair hm4 hm ty (padShift hm4 ty tau P) e))) = a,
            pasteLine PX PZ d S (pairCX (subPair hm4 hm ty P e))
              (pairCZ (subPair hm4 hm ty P e)) q := by
  classical
  simp only [padLineMats]
  rw [← Finset.smul_sum, Finset.sum_comm]
  refine congrArg (fun A => (((Fintype.card (SubRand F m) : ℝ)⁻¹ : ℝ) : ℂ) • A)
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [sum_filter_fiber (fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
    padCombine hm4 hm ty d P e.1 e.2 q) (fun f => LinePoly.eval f tau = a)]
  refine Finset.sum_congr (Finset.filter_congr fun q _ => ?_) fun _ _ => rfl
  rw [eval_padCombine hm4 hm ty PX PZ hbaseX hdirX hbaseZ hdirZ P e.1 e.2 q
    (subZ hm4 hm ty (padShift hm4 ty tau P) e.2).pt
    (subX hm4 hm (padShift hm4 ty tau P) e.1).pt tau]
  exact Iff.rfl

end POVM

end MIPRE.QLD

end
end

/- MIPRE.Background.QLD.SwapMeasure -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Conjugating the exact Pauli *measurement* by the swap unitary

`MIPRE/Background/QLD/SwapUnitary.lean` conjugates the exact Pauli *observable*: the two signs
cancel and `V W~^e(u) V^dagger = Id (x) tau^W(e . u)`, exactly. Item 2 of `lem:qld-swap` needs the
same statement one level down, on the measurement the observable is read off --- the appendix's
display `eq:qld-unitary-6`,

`V M~^{W,u}_a V^dagger = Id (x) tau^W_{[g_h(u) = a]}` ,

again exactly. This file is that identity.

## What conjugation does to a spectral projector

The observable's proof only needed the twisted commutation relation, which says conjugation by the
ancilla factor multiplies each Weyl operator by a character. On the *projectors* that becomes a
shift: a spectral projector is the Fourier average of the family against a character
(`proj_def`), two characters multiply by adding their labels, and so conjugation moves the
eigenvalue pattern by the label of the twist (`conj_proj_of_sign`). A syndrome projector is the
sum of the spectral projectors over a level set of the pairing with the probe, so its outcome
moves by the shift's own pairing with the probe (`conj_syn_of_sign`).

In `M~^{W,u}_a` the outcome carried at the pair outcome `p` is `cd(pi p) . u + a`, and the shift
conjugation applies there is `cd(pi p)`, whose pairing with `u` is that same `cd(pi p) . u`. The
two cancel --- in characteristic two, `x + a + x = a` --- so every factor of the conjugated sum is
the *same* syndrome projector `tau^W_{[g_h(u)=a]}`, with the pair outcome gone from it, and the
measurement in front sums to the identity.

That cancellation is the paper's relabelling `h' = h + coded(g_W)`, the passage its `\cnote`
records as repaired: the repair was to keep `coded(g_W) . ind_m(u)` rather than the false
`g_W(u)` throughout, and what makes the relabelling exact here is that the shift and the outcome
are written with the same `cd(pi p) . u` by construction.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The exact half is stated over
any `⋆`-algebra `R`, as `ExactPauli.lean` and `SwapUnitary.lean` are: the pair measurement is a
projective measurement in `R`, the conjugated measurement a matrix over `R` on the register, and
`Id (x) B` is `smulKron 1 B`. The single-vector and two-party estimates are stated in a state model
and in a bipartite model. The interface half lives in the physical model `phys N K` of a pair
measurement on the first cut (`CutSimul`): the exact Pauli measurement is the first player's
`mTildePOVM`, and the strategy's own point and Pauli measurements are read there with the registers
inert (`physInert`), an embedding of `N` along which the game's consistencies transfer unchanged.
The matrix route's regrouping of the cut (`inconsistency_regroupVec`) and its reduction of the
padded state (`bornProb_padded`, `inconsistency_padded`) are those transfers
(`BipartiteModel.Embedding.inconsistency_pushforward`), and the transport of an expectation to a
nearby state is `StateModel.abs_qform_sub_qform_le` of `MIPRE/Foundations/ModelCalculus.lean`.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {G : Type*} [Fintype G] [DecidableEq G]

set_option linter.unusedSectionVars false

/-! ## A twist of the family is a shift of its projectors -/

section Conj

variable {w : (n → F) → Matrix (n → F) (n → F) ℂ} {U : Matrix (n → F) (n → F) ℂ} {s : n → F}

/-- **Conjugation that twists a Weyl family by a character shifts its spectral projectors.** The
projector at the pattern `e` is the Fourier average against the character of `e`; conjugating
multiplies the term at `a` by the character of `s`, and the two characters compose by adding their
labels. -/
theorem conj_proj_of_sign (h : ∀ a, U * w a * Uᴴ = sgn (trDot a s) • w a) (e : n → F) :
    U * proj w e * Uᴴ = proj w (e + s) := by
  rw [proj_def, proj_def, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, h a, smul_smul, ← sgn_add, ← trDot_add_right]

/-- **...and shifts a syndrome projector's outcome by the shift's own pairing with the probe.**
The level set of the pairing at `a` is carried onto the level set at `a + s . v` by adding `s`,
which is an involution of the index group in characteristic two. -/
theorem conj_syn_of_sign (h : ∀ a, U * w a * Uᴴ = sgn (trDot a s) • w a) (v : n → F) (a : F) :
    U * syn w v a * Uᴴ = syn w v (a + dotF s v) := by
  classical
  have hadd : ∀ e : n → F, dotF (e + s) v = dotF e v + dotF s v := fun e => by
    rw [dotF_comm, dotF_add_right, dotF_comm v e, dotF_comm v s]
  rw [syn, syn, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun e (_ : e ∈ univ.filter fun e => dotF e v = a) =>
      conj_proj_of_sign h e]
  refine Finset.sum_equiv (Equiv.addRight s) (fun e => ?_) (fun e _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, hadd]
  exact ⟨fun he => by rw [he], fun he => add_right_cancel he⟩

end Conj

/-! ## Display `eq:qld-unitary-6` -/

section Measure

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] {S : G × G → R}
  {cd : G → (n → F)}

/-- **Conjugation by the swap unitary strips the pair measurement off the exact Pauli
measurement.** For a family each of whose operators the ancilla factor twists by the character of
`cd (pi p)` --- the very shift the outcome of `M~^{W,u}_a` is written with --- the two cancel and
only the bare syndrome projector survives:
`V M~^{W,u}_a V^dagger = Id (x) tau^W_{[g_h(u) = a]}`. -/
theorem swapU_conj_mTilde (hS : IsPVMIn S) {pi : G × G → G}
    {w : (n → F) → Matrix (n → F) (n → F) ℂ}
    (h : ∀ (p : G × G) (b : n → F),
      uOf cd p * w b * (uOf cd p)ᴴ = sgn (trDot b (cd (pi p))) • w b)
    (u : n → F) (a : F) :
    swapU S cd * mTilde S pi cd w u a * star (swapU S cd) = smulKron 1 (syn w u a) := by
  rw [mTilde_eq_sTensor, swapU, sTensor_mul hS, sTensor_conjTranspose hS, sTensor_mul hS]
  rw [show (fun p => uOf cd p * syn w u (dotF (cd (pi p)) u + a) * (uOf cd p)ᴴ)
      = fun _ => syn w u a from funext fun p => by
    rw [conj_syn_of_sign (h p) u (dotF (cd (pi p)) u + a)]
    congr 1
    rw [add_comm (dotF (cd (pi p)) u) a, add_assoc, add_self_eq_zero', add_zero]]
  show (∑ p, smulKron (S p) (syn w u a)) = smulKron 1 (syn w u a)
  rw [← sum_kron, hS.sum_eq_one]

/-- **The `X`-side identity.** -/
theorem swapU_conj_mTilde_X (hS : IsPVMIn S) (u : n → F) (a : F) :
    swapU S cd * mTilde S Prod.fst cd wX u a * star (swapU S cd) = smulKron 1 (syn wX u a) :=
  swapU_conj_mTilde hS (fun p b => uOf_conj_wX cd p b) u a

/-- **The `Z`-side identity.** -/
theorem swapU_conj_mTilde_Z (hS : IsPVMIn S) (u : n → F) (a : F) :
    swapU S cd * mTilde S Prod.snd cd wZ u a * star (swapU S cd) = smulKron 1 (syn wZ u a) :=
  swapU_conj_mTilde hS (fun p b => by rw [uOf_conj_wZ, trDot_comm]) u a

end Measure

/-! ## Display `eq:qld-unitary-7`: the deviation of two measurements on one party

The endgame of item 2 opens by expanding the squared deviation of the conjugated Pauli measurement
from the bare ancilla family. Both act on the *same* party, so the bipartite expansion
`BipartiteModel.one_sub_sum_bornProb_eq` does not apply; the same three-term expansion does, with
the two diagonal sums exactly one because both families are projective. -/

section Deviation

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] {Λ : Type*} [Fintype Λ]
  [DecidableEq Λ]

/-- **The summed deviation of two projective measurements on one party is twice one minus their
agreement.** The cross term appears twice and the two copies are conjugate, so no real part
survives in the statement --- `qform` is already the real part, and the flipped product has the
same one. -/
theorem sum_snorm_sq_sub_eq_two_sub {M : StateModel 𝒞} (hM : ‖M.ψ‖ = 1) {A T : Λ → 𝒞}
    (hA : IsPVMIn A) (hT : IsPVMIn T) :
    ∑ h, M.snorm (A h - T h) ^ 2 = 2 - 2 * ∑ h, M.qform (A h * T h) := by
  have hterm : ∀ h : Λ, M.snorm (A h - T h) ^ 2
      = M.qform (A h) + M.qform (T h) - 2 * M.qform (A h * T h) := by
    intro h
    have hflip : M.qform (T h * A h) = M.qform (A h * T h) := by
      rw [← M.qform_star (T h * A h), star_mul, hA.star_eq, hT.star_eq]
    rw [M.snorm_sq_eq_qform, star_sub, hA.star_eq, hT.star_eq,
      show (A h - T h) * (A h - T h)
          = A h * A h + T h * T h - A h * T h - T h * A h from by noncomm_ring,
      hA.idem, hT.idem, M.qform_sub, M.qform_sub, M.qform_add, hflip]
    ring
  rw [Finset.sum_congr rfl fun h (_ : h ∈ univ) => hterm h, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← M.qform_sum, ← M.qform_sum, hA.sum_eq_one,
    hT.sum_eq_one, M.qform_one hM]
  ring

end Deviation

/-! ## Display `eq:qld-unitary-8`: the off-diagonal agreement

The endgame's one estimate is Schwartz--Zippel, in the same packaging as `eq:qld-pulling-12`: a
sum weighted by Born probabilities, restricted to the pairs whose two encoded polynomials agree at
the sampled point. Here the index is a *pair* of Pauli outcomes and the diagonal is excluded by
the weight rather than by the index set, which is why `sum_uniform_agree_mass_le` asks for the
polynomials to be distinct only where the weight is nonzero. -/

section Agree

open MIPRE.LIDT MIPRE.LowDegree

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]
  {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **The off-diagonal agreement of two projective families across the parties costs `md/q`**,
when the index is encoded injectively by low-individual-degree polynomials. The weights are Born
probabilities of a pair of projective measurements, so they are nonnegative and sum to one. -/
theorem sum_uniform_agree_bornProb_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {M : BipartiteModel 𝒞 𝒜 ℬ} (hM : ‖M.ψ‖ = 1)
    {A : Λ → 𝒜} {T : Λ → ℬ} (hA : IsPVMIn A) (hT : IsPVMIn T)
    {enc : Λ → LowIndDegPoly (F := F) (m := m) (d := d)}
    (hinj : ∀ h h' : Λ, h ≠ h' → (enc h).toMv ≠ (enc h').toMv) :
    ∑ u, uniform (Point F m) u
        * ∑ hh ∈ univ.filter fun hh : Λ × Λ => (enc hh.1).eval u = (enc hh.2).eval u,
            (if hh.1 = hh.2 then (0 : ℝ) else M.bornProb (A hh.1) (T hh.2))
      ≤ (m : ℝ) * d / Fintype.card F := by
  have hnn : ∀ hh : Λ × Λ,
      (0 : ℝ) ≤ if hh.1 = hh.2 then (0 : ℝ) else M.bornProb (A hh.1) (T hh.2) := fun hh => by
    split_ifs
    · exact le_rfl
    · exact M.bornProb_nonneg (hA.nonneg _) (hT.nonneg _)
  refine sum_uniform_agree_mass_le (p := fun hh : Λ × Λ => enc hh.1)
    (q := fun hh : Λ × Λ => enc hh.2) _
    (fun hh h0 => hinj hh.1 hh.2 fun he => h0 (if_pos he)) hnn ?_
  calc ∑ hh : Λ × Λ, (if hh.1 = hh.2 then (0 : ℝ) else M.bornProb (A hh.1) (T hh.2))
      ≤ ∑ hh : Λ × Λ, M.bornProb (A hh.1) (T hh.2) :=
        Finset.sum_le_sum fun hh _ => by
          split_ifs
          · exact M.bornProb_nonneg (hA.nonneg _) (hT.nonneg _)
          · exact le_rfl
    _ = 1 := by
        rw [Fintype.sum_prod_type,
          Finset.sum_congr rfl fun h (_ : h ∈ univ) => (M.bornProb_sum_right (A h) univ T).symm,
          hT.sum_eq_one, ← M.bornProb_sum_left, hA.sum_eq_one, M.bornProb_one_one hM]

end Agree

/-! ## Display `eq:qld-unitary-5`: the triangle chain

Three consistencies chain to a fourth. The paper's `fact:triangle-for-simeq` item 1 is already in
Foundations as `BipartiteModel.agreeSum_triangle`, on the *agreement* of two families of POVMs; the
appendix's interface states everything as an *inconsistency* instead, and the two are the same
number (`sum_bornProb_diag_eq`). This is the adapter, and with it `eq:qld-unitary-5` is the
estimate applied to `eq:qld-unitary-2`, `-3` and `-4`.

The constant is the Lean one, `11 delta` where the paper has `9 delta`: the padding into a
four-dimensional auxiliary space that buys the `9` is what `agreeSum_triangle` does without, and
`delta_qld` absorbs the difference. -/

section Triangle

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {X Λ : Type*} [Fintype X] [Fintype Λ] [DecidableEq Λ]

/-- **The agreement triangle, read as inconsistencies.** `A` against `D` through `B` and `C`,
where the two middle legs share a family on each side. -/
theorem inconsistency_triangle {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {M : BipartiteModel 𝒞 𝒜 ℬ} (hM : ‖M.ψ‖ = 1) (A C : X → POVMIn Λ 𝒜)
    (B D : X → POVMIn Λ ℬ) {δ : ℝ} (hAB : M.inconsistency μ A B ≤ δ)
    (hCB : M.inconsistency μ C B ≤ δ) (hCD : M.inconsistency μ C D ≤ δ) :
    M.inconsistency μ A D ≤ 11 * δ := by
  have hbridge : ∀ (P : X → POVMIn Λ 𝒜) (Q : X → POVMIn Λ ℬ),
      1 - M.agreeSum μ P Q = M.inconsistency μ P Q := fun P Q => by
    rw [BipartiteModel.agreeSum, sum_bornProb_diag_eq hμ1 hM P Q]
    ring
  have h := M.agreeSum_triangle (δ := δ) hμ0 hμ1 hM A C B D
    ((hbridge A B).symm ▸ hAB) ((hbridge C B).symm ▸ hCB) ((hbridge C D).symm ▸ hCD)
  rwa [hbridge] at h

end Triangle

/-! ## The same, on the interface of `lem:qld-simultaneous`

The swap unitary of the appendix is built from the simultaneous pair measurement, so at the
interface it is `swapU` of `SA` along `cubeData`, and the identity above applies at both bases at
once: `PolyPair.proj .X` is the first projection and `weylOf .X` is `wX`, and likewise for `Z`, so
the two instances are the two cases of `Bas`. -/

section Interface

open MIPRE.LIDT MIPRE.LowDegree

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- **The `(Pauli, W)` measurement, read at a point.** The paper's
`M^{(Pauli,W)}_{[g_h(u) = a]}`: the strategy's Pauli measurement coarse-grained by the value at
`u` of the low-degree encoding of the answer it returns. -/
def pauliAtPOVM {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (u : Point F m) : POVMIn F R :=
  (P (.pauli W)).map (rdPauli u)

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-! ## The two middle legs, from the game

`eq:qld-unitary-5`'s two middle legs are `lem:qld-win`'s items 1 and 3, which the game supplies as
*cross-party deviations* averaged over the verifier's content. Three steps turn each into the
inconsistency the triangle wants: the point question a content asks is the point the content
carries, so the average over contents of a function of that point is the uniform average over
points (`sum_content_pt`); and for projective families the deviation is exactly twice the
inconsistency. Nothing here is an estimate --- the estimate is `agree_subtest_le`, and it is
already in. -/

section GameLegs

variable {ε : ℝ}

/-- **A cross-party deviation is exactly twice the inconsistency**, for projective families on a
unit state. Only `≤` holds for POVMs (`BipartiteModel.xSqNorm_sum_le_two_mul`); what makes it an
equality here is that both families' masses are exactly one. -/
theorem inconsistency_eq_half_xPovmDist {X Λ : Type*} [Fintype X] [Fintype Λ] [DecidableEq Λ]
    {M : BipartiteModel 𝒞 𝒜 ℬ} (μ : X → ℝ) (hM : ‖M.ψ‖ = 1) (P : X → POVMIn Λ 𝒜)
    (Q : X → POVMIn Λ ℬ) (hP : ∀ x, IsPVMIn (P x).op) (hQ : ∀ x, IsPVMIn (Q x).op) :
    M.inconsistency μ P Q = M.xPovmDist μ P Q / 2 := by
  rw [show M.inconsistency μ P Q = ∑ x, μ x * pairInconsistency M (P x) (Q x) from rfl,
    BipartiteModel.xPovmDist, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := sum_diag_eq_one_sub hM (P x) (Q x)
  have h2 := M.one_sub_sum_bornProb_eq hM (hP x) (hQ x)
  rw [mul_div_assoc]
  congr 1
  linarith

/-- **The game's point--point consistency**, as an inconsistency over uniform points: item 1 of
`lem:qld-win` at the type `(Point, W)`, read through the answer's field element. -/
theorem inconsistency_pt_pt_le {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
    {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
    (hM : ‖M.ψ‖ = 1) (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε)
    (hPA : ∀ q, IsPVMIn (PA q).op) (hPB : ∀ q, IsPVMIn (PB q).op) (W : Bas) :
    M.inconsistency (uniform (Point F m)) (fun u => ptAtPOVM PA W u)
        (fun u => ptAtPOVM PB W u) ≤ 86 * ε := by
  have hP : ∀ u : Point F m, IsPVMIn (ptAtPOVM PA W u).op :=
    fun u => POVMIn.isPVMIn_map (hPA _) _
  have hQ : ∀ u : Point F m, IsPVMIn (ptAtPOVM PB W u).op :=
    fun u => POVMIn.isPVMIn_map (hPB _) _
  rw [inconsistency_eq_half_xPovmDist (uniform (Point F m)) hM _ _ hP hQ,
    BipartiteModel.xPovmDist,
    ← sum_content_pt W fun u => ∑ o : F, M.xSqNorm ((ptAtPOVM PA W u).op o)
      ((ptAtPOVM PB W u).op o)]
  have h := item_consistency (hm := hm) hM hfail (.point W) (φ := rdVal)
  rw [BipartiteModel.xPovmDist] at h
  simp only [show ∀ c : Content F m, (PA (Content.question hm c (Ty.point W))).map rdVal
      = ptAtPOVM PA W (c.pt W) from fun _ => rfl,
    show ∀ c : Content F m, (PB (Content.question hm c (Ty.point W))).map rdVal
      = ptAtPOVM PB W (c.pt W) from fun _ => rfl] at h
  linarith

/-- **The game's point--Pauli consistency**, likewise: item 3 of `lem:qld-win`, the low-degree
encoding of the Pauli answer evaluated at the sampled point against the point answer. -/
theorem inconsistency_pt_pauli_le {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
    {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
    (hM : ‖M.ψ‖ = 1) (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε)
    (hPA : ∀ q, IsPVMIn (PA q).op) (hPB : ∀ q, IsPVMIn (PB q).op) (W : Bas) :
    M.inconsistency (uniform (Point F m)) (fun u => ptAtPOVM PA W u)
        (fun u => pauliAtPOVM PB W u) ≤ 86 * ε := by
  have hP : ∀ u : Point F m, IsPVMIn (ptAtPOVM PA W u).op :=
    fun u => POVMIn.isPVMIn_map (hPA _) _
  have hQ : ∀ u : Point F m, IsPVMIn (pauliAtPOVM PB W u).op :=
    fun u => POVMIn.isPVMIn_map (hPB _) _
  rw [inconsistency_eq_half_xPovmDist (uniform (Point F m)) hM _ _ hP hQ,
    BipartiteModel.xPovmDist,
    ← sum_content_pt W fun u => ∑ o : F, M.xSqNorm ((ptAtPOVM PA W u).op o)
      ((pauliAtPOVM PB W u).op o)]
  have h := item_pauli_consistency (hm := hm) hM hfail W
  simp only [show ∀ c : Content F m, (PA (Content.question hm c (Ty.point W))).map rdVal
      = ptAtPOVM PA W (c.pt W) from fun _ => rfl,
    show ∀ c : Content F m, (PB (Content.question hm c (Ty.pauli W))).map (rdPauli (c.pt W))
      = pauliAtPOVM PB W (c.pt W) from fun _ => rfl] at h
  linarith

end GameLegs

variable [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [StarProper ℬ]

namespace SimulPair

section Generic

variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']
variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ}

variable (P : SimulPair M S K ι δ)

/-- **Alice's swap unitary**, built from the simultaneous pair measurement along the encoding: a
matrix over `K`'s first algebra on the register. -/
def swapA : Matrix (Anc F m) (Anc F m) 𝒜' :=
  swapU P.SA.op cubeData

theorem swapA_mul_conjTranspose [StarModule ℂ 𝒜'] : P.swapA * star P.swapA = 1 :=
  swapU_mul_conjTranspose P.SA_proj

theorem swapA_conjTranspose_mul [StarModule ℂ 𝒜'] : star P.swapA * P.swapA = 1 :=
  swapU_conjTranspose_mul P.SA_proj

/-- **Display `eq:qld-unitary-6` at the interface.** -/
theorem swapU_conj_mTildeAt [StarModule ℂ 𝒜'] (W : Bas) (u : Point F m) (a : F) :
    P.swapA * P.mTildeAt W u a * star P.swapA = smulKron 1 (syn (weylOf W) (indVec u) a) := by
  rw [SimulPair.swapA, SimulPair.mTildeAt]
  cases W with
  | X => exact swapU_conj_mTilde_X P.SA_proj (indVec u) a
  | Z => exact swapU_conj_mTilde_Z P.SA_proj (indVec u) a

end Generic

/-! ### On the physical model

The three legs of `eq:qld-unitary-5` are read on the physical state: the exact Pauli measurement is
an operator of the physical model's first player (`mTildePOVM`), and the strategy's own point and
Pauli measurements are read there with the registers inert (`physInert`). The game's consistencies
are statements about the strategy's measurements on the model's own state, and the embedding
carries them to the physical state unchanged. -/

section Physical

variable {hm : m ∣ Fintype.card F} {N : BipartiteModel 𝒞 𝒜 ℬ}
  {S : N.ProjStrat (qldGame (d := d) hm)} {K : ℕ} {δ : ℝ}

/-- **Display `eq:qld-unitary-5` at the interface.** The exact Pauli measurement agrees with the
strategy's `(Pauli, W)` measurement, read at the sampled point, to within eleven times whatever
bounds the three legs. Its own leg is item 1 of Lemma `lem:qld-exact-paulis`
(\texttt{inconsistency\_mTilde\_le}); the two middle legs are the game's own consistencies ---
point against point and point against Pauli --- and are hypotheses here, stated on the physical
state with the strategy's measurements read along \texttt{physInert}. -/
theorem inconsistency_mTilde_pauli_le (P : CutSimul N S K δ) (W : Bas) {δ' : ℝ}
    (hpt : (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m))
        (fun u => (ptAtPOVM S.PA W u).pushforward (physInert (Anc F m) F m d N K).ΦA
          (physInert (Anc F m) F m d N K).ΦA_one)
        (fun u => (ptAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one) ≤ δ')
    (hpauli : (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m))
        (fun u => (ptAtPOVM S.PA W u).pushforward (physInert (Anc F m) F m d N K).ΦA
          (physInert (Anc F m) F m d N K).ΦA_one)
        (fun u => (pauliAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one) ≤ δ')
    (hmt : (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m))
        (fun u => P.mTildePOVM W u)
        (fun u => (ptAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one) ≤ δ') :
    (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m))
        (fun u => P.mTildePOVM W u)
        (fun u => (pauliAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one)
      ≤ 11 * δ' :=
  inconsistency_triangle (uniform_nonneg (Point F m)) (sum_uniform_eq_one (Point F m))
    P.mVec_unit _ (fun u => (ptAtPOVM S.PA W u).pushforward (physInert (Anc F m) F m d N K).ΦA
      (physInert (Anc F m) F m d N K).ΦA_one) _ _ hmt hpt hpauli

/-- **Display `eq:qld-unitary-5`, with its two middle legs read on the strategy's own state.**
This is the form the game supplies them in: `agree_subtest_le` bounds a cross-party deviation of
the strategy's measurements on the model's state, and nothing there knows about the registers. -/
theorem inconsistency_mTilde_pauli_le' (P : CutSimul N S K δ) (W : Bas) {δ' : ℝ}
    (hpt : N.inconsistency (uniform (Point F m)) (fun u => ptAtPOVM S.PA W u)
      (fun u => ptAtPOVM S.PB W u) ≤ δ')
    (hpauli : N.inconsistency (uniform (Point F m)) (fun u => ptAtPOVM S.PA W u)
      (fun u => pauliAtPOVM S.PB W u) ≤ δ')
    (hmt : (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m))
        (fun u => P.mTildePOVM W u)
        (fun u => (ptAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one) ≤ δ') :
    (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m))
        (fun u => P.mTildePOVM W u)
        (fun u => (pauliAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one)
      ≤ 11 * δ' :=
  P.inconsistency_mTilde_pauli_le W
    (by rw [(physInert (Anc F m) F m d N K).inconsistency_pushforward]; exact hpt)
    (by rw [(physInert (Anc F m) F m d N K).inconsistency_pushforward]; exact hpauli) hmt

/-- **Display `eq:qld-unitary-5`, from the game's soundness and item 1 of
`lem:qld-exact-paulis` alone.** The two middle legs are now discharged: they are items 1 and 3 of
`lem:qld-win` at the point and Pauli types, and `86 = 172/2` is `agree_subtest_le`'s constant
halved by the passage from a cross-party deviation to an inconsistency. -/
theorem inconsistency_mTilde_pauli_le_of_win (P : CutSimul N S K δ) {ε δ' : ℝ}
    (hfail : 1 - S.value ≤ ε) (W : Bas) (hε : 86 * ε ≤ δ')
    (hmt : (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m))
        (fun u => P.mTildePOVM W u)
        (fun u => (ptAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one) ≤ δ') :
    (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m))
        (fun u => P.mTildePOVM W u)
        (fun u => (pauliAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one)
      ≤ 11 * δ' :=
  P.inconsistency_mTilde_pauli_le' W
    (le_trans (inconsistency_pt_pt_le S.ψ_unit hfail S.projA S.projB W) hε)
    (le_trans (inconsistency_pt_pauli_le S.ψ_unit hfail S.projA S.projB W) hε) hmt

end Physical

end SimulPair

end Interface

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.PaddedLines -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The padded line measurement's consistency

Blueprint `lem:qld-padded-lines`, the analytic half. `Combine.lean` built the measurement; this file
proves it consistent with the padded point measurement on the padded line-point law.

The paper chains three Cauchy--Schwarz claims here. They are not needed for this construction, and
`reports/padded-lines-product-law.md` says why: the joint law of the two sublines-with-points is
*exactly* a product of the two marginals at a fixed padded seed, so the product form of the
pairs-of-lines lemma applies directly. What is left is a single coarse-graining step, and that is
what this file adds.

* **Coarse-graining both sides the same way can only increase agreement.**
  `sum_bornProb_le_fibre`, for bare nonnegative families rather than `POVMIn` structures --- which
  is what the pasted line measurement is.
* **The two coarse-grained families.** `ptComb` is the combined point measurement read along the
  linear form `(a, b)`, the paper's `Q-hat^{x,z,alpha,beta}`; `lineComb` is the pasted line
  measurement coarse-grained by the combining map. `lineComb_eq_sum_pasteFib` identifies the second
  as a coarse-graining of the first coarse-graining, which is what makes them comparable.
* **The bound.** `padded_lines_consistency`: the two disagree by at most `m^2 * delta_P` on the
  padded line-point law, at every padded seed and line type.

The `m^2` and the functional form are discussed in the report: it is `poly(m) * poly(eps, md/q)`
rather than the `m * poly(eps, md/q)` the blueprint statement advertises, which
`lem:qld-simultaneous`'s `a(md)^a` prefactor absorbs.

## In a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The pasted line measurement and
its coarse-grainings (`pasteFib`, `lineComb`) are families of elements of
`Matrix (Anc F m) (Anc F m) R` over a player's ordered `⋆`-algebra, and the consistency bound is an
**agreement bound in the expanded model `M.reg (Anc F m)`**: the combined point measurement is the
first player's sandwich `M-hat^Z_b M-hat^X_a M-hat^Z_b` itself, read along `(alpha, beta)`
(`ptComb`), not a dilation of it. That is the form `pairs_of_lines_prod_of_items` now returns, and
it is also what the padded strategy measures, so no compression is needed downstream. The
exchanged player is the same statement for `M.swap`, read back through `hatVec_swapVec_xSqNorm`
and `hatVec_swapVec_bornProb`. Positivity is the model's order: the two coarse-graining lemmas
take nonnegative families, and the name `posSemidef_pasteFib` is kept for a nonnegativity
statement.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LIDT.CL
open scoped Kronecker ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

/-! ## Coarse-graining a Born sum -/

section Born

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **Coarse-graining both sides the same way can only increase agreement.** The `POVMIn` version
is `BipartiteModel.sum_bornProb_le_map`; here the families are bare nonnegative families, which is
the shape the pasted line measurement comes in. -/
theorem sum_bornProb_le_fibre {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (M : BipartiteModel 𝒞 𝒜 ℬ) (P : ι → 𝒜) (Q : ι → ℬ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (f : ι → κ) :
    ∑ i, M.bornProb (P i) (Q i)
      ≤ ∑ k : κ, M.bornProb (∑ i ∈ univ.filter fun i => f i = k, P i)
          (∑ i ∈ univ.filter fun i => f i = k, Q i) := by
  classical
  refine le_trans (le_of_eq (sum_fiber f fun _ i => M.bornProb (P i) (Q i)))
    (Finset.sum_le_sum fun k _ => ?_)
  rw [M.bornProb_sum_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  exact Finset.single_le_sum (f := fun j => M.bornProb (P i) (Q j))
    (fun j _ => M.bornProb_nonneg (hP i) (hQ j)) hi

/-- **A Born sum on the diagonal of two POVMs is at most one.** -/
theorem sum_bornProb_diag_le_one {ι : Type*} [Fintype ι] {M : BipartiteModel 𝒞 𝒜 ℬ}
    (hM : ‖M.ψ‖ = 1) (P : ι → 𝒜) (Q : ι → ℬ) (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hPs : ∑ i, P i = 1) (hQs : ∑ i, Q i = 1) :
    ∑ i, M.bornProb (P i) (Q i) ≤ 1 := by
  classical
  refine le_trans ?_ (le_of_eq (M.bornProb_one_one hM))
  rw [← hPs, ← hQs, M.bornProb_sum_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.single_le_sum (f := fun j => M.bornProb (P i) (Q j))
    (fun j _ => M.bornProb_nonneg (hP i) (hQ j)) (mem_univ i)

end Born

/-! ## The two coarse-grained families -/

section Comb

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {hm : m ∣ Fintype.card F}

/-- The pasted line measurement's own outcome map: each side's polynomial read at the parameter of
its own subline. -/
def pasteEval (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z) (cX cZ : Content F m)
    (q : LinePoly F (m * d) × LinePoly F (m * d)) : F × F :=
  (LinePoly.eval q.1 (PX.param cX), LinePoly.eval q.2 (PZ.param cZ))

/-- **The combined point measurement along the linear form `(a, b)`**: the paper's
`Q-hat^{x,z,alpha,beta}`, as the coarse-graining of a family indexed by pairs, in any additive
monoid. -/
def ptComb {N : Type*} [AddCommMonoid N] (Q : F × F → N) (a b : F) (v : F) : N :=
  ∑ r ∈ univ.filter fun r : F × F => a * r.1 + b * r.2 = v, Q r

section Ops

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [PartialOrder R]
  [StarOrderedRing R] [StarProper R]

/-- The pasted line measurement coarse-grained by that map --- the family the product form of
`lem:qld-pairs-of-lines` bounds. -/
def pasteFib (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z) (d : ℕ)
    (S : Question F m → POVMIn (Answer F m d) R) (cX cZ : Content F m) (r : F × F) :
    Matrix (Anc F m) (Anc F m) R :=
  ∑ q ∈ univ.filter fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
      LinePoly.eval q.1 (PX.param cX) = r.1 ∧ LinePoly.eval q.2 (PZ.param cZ) = r.2,
    pasteLine PX PZ d S cX cZ q

theorem pasteFib_eq (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z) (d : ℕ)
    (S : Question F m → POVMIn (Answer F m d) R) (cX cZ : Content F m) (r : F × F) :
    pasteFib PX PZ d S cX cZ r
      = ∑ q ∈ univ.filter fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
          pasteEval PX PZ cX cZ q = r, pasteLine PX PZ d S cX cZ q := by
  classical
  refine Finset.sum_congr (Finset.filter_congr fun q _ => ?_) fun _ _ => rfl
  rw [pasteEval, Prod.ext_iff]

/-- Each element of the coarse-grained pasted family is nonnegative. -/
theorem posSemidef_pasteFib {S : Question F m → POVMIn (Answer F m d) R}
    (hS : ∀ q, IsPVMIn (S q).op) (PX : LinePres F m hm .X)
    (PZ : LinePres F m hm .Z) (cX cZ : Content F m) (r : F × F) :
    0 ≤ pasteFib PX PZ d S cX cZ r :=
  Finset.sum_nonneg fun q _ => posSemidef_pasteLine hS PX PZ cX cZ q

theorem sum_pasteFib {S : Question F m → POVMIn (Answer F m d) R}
    (hS : ∀ q, IsPVMIn (S q).op) (PX : LinePres F m hm .X)
    (PZ : LinePres F m hm .Z) (cX cZ : Content F m) :
    ∑ r : F × F, pasteFib PX PZ d S cX cZ r = 1 := by
  classical
  rw [Finset.sum_congr rfl fun r (_ : r ∈ (univ : Finset (F × F))) =>
    pasteFib_eq PX PZ d S cX cZ r,
    ← sum_fiber (fun q : LinePoly F (m * d) × LinePoly F (m * d) => pasteEval PX PZ cX cZ q)
      fun _ q => pasteLine PX PZ d S cX cZ q]
  exact sum_pasteLine hS PX PZ cX cZ

/-- **The pasted line measurement coarse-grained by the combining map at `(a, b)`.** Averaged over
the fresh randomness this is `padLineMats` read at the sampled point; see
`sum_filter_padLineMats`. -/
def lineComb (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z) (d : ℕ)
    (S : Question F m → POVMIn (Answer F m d) R) (cX cZ : Content F m) (a b : F) (v : F) :
    Matrix (Anc F m) (Anc F m) R :=
  ∑ q ∈ univ.filter fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
      a * LinePoly.eval q.1 (PX.param cX) + b * LinePoly.eval q.2 (PZ.param cZ) = v,
    pasteLine PX PZ d S cX cZ q

/-- **The line side is a coarse-graining of the fibre family**, along the same linear form. This is
what lets the two be compared by `sum_bornProb_le_fibre`. -/
theorem lineComb_eq_sum_pasteFib (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z) (d : ℕ)
    (S : Question F m → POVMIn (Answer F m d) R) (cX cZ : Content F m) (a b : F) (v : F) :
    lineComb PX PZ d S cX cZ a b v
      = ∑ r ∈ univ.filter fun r : F × F => a * r.1 + b * r.2 = v,
        pasteFib PX PZ d S cX cZ r := by
  classical
  rw [Finset.sum_congr rfl fun r (_ : r ∈ univ.filter fun r : F × F => a * r.1 + b * r.2 = v) =>
    pasteFib_eq PX PZ d S cX cZ r,
    sum_filter_fiber (fun q : LinePoly F (m * d) × LinePoly F (m * d) => pasteEval PX PZ cX cZ q)
      (fun r : F × F => a * r.1 + b * r.2 = v) fun q => pasteLine PX PZ d S cX cZ q]
  rfl

end Ops

end Comb

/-! ## The axis-parallel degree bound

The degree computation of `lem:qld-axis-degree`: on an axis-parallel line the expansion adds a
polynomial of degree at most **one**, because the restriction of a multilinear polynomial to
`u_0 + t e_j` is affine in `t` (`natDegree_lineRestrict_single_le`), so an outcome built from a legal
axis answer has degree at most `d` as soon as `d >= 1`.

What this does *not* give is the support claim of `lem:qld-axis-degree`. The strategy's line
measurement is indexed by *all* answers, and a `dpoly` answer to an axis-parallel question --- which
the decider rejects, but for which the measurement still has an element --- produces an outcome of
degree up to `md`. Turning the computation below into the lemma means modifying the measurement to
send those answers to a default outcome and paying the format-failure probability, which is not done
here; that is why `lem:qld-padded-lines` states its degree-`d` clause conditionally on
`lem:qld-axis-degree`. -/

section AxisDegree

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

theorem DegLE.add {n k : ℕ} {f g : LinePoly F n} (hf : DegLE f k) (hg : DegLE g k) :
    DegLE (f + g) k := fun i hi => by
  show f i + g i = 0
  rw [hf i hi, hg i hi, add_zero]

theorem degLE_zero {n k : ℕ} : DegLE (0 : LinePoly F n) k := fun _ _ => rfl

theorem degLE_padLine {k n : ℕ} (f : LinePoly F k) : DegLE (padLine n f) k := fun i hi => by
  show (if h : (i : ℕ) < k + 1 then f ⟨i, h⟩ else 0) = 0
  rw [dif_neg (by omega)]

/-- A line outcome read off an answer that is not a diagonal-line answer has degree at most `d`. -/
theorem degLE_rdLine {n : ℕ} (a : Answer F m d)
    (hne : ∀ g : LinePoly F (m * d), a ≠ .dpoly g) : DegLE (rdLine n a) d := by
  cases a with
  | val x => exact degLE_zero
  | apoly f => exact degLE_padLine f
  | dpoly g => exact absurd rfl (hne g)
  | pauliAns h => exact degLE_zero
  | bit b => exact degLE_zero
  | bitPair beta => exact degLE_zero
  | bitTriple alpha => exact degLE_zero

/-- **The expansion adds degree at most one on an axis-parallel line.** -/
theorem degLE_lineCoeffs_aline {n : ℕ} (u₀ : Point F m) (j : Fin m) (h : Anc F m) :
    DegLE (lineCoeffs n u₀ (Pi.single j 1 : Point F m) (MIPRE.LowDegree.ldEnc h)) 1 :=
  fun i hi => by
  show (MIPRE.LowDegree.lineRestrict u₀ (Pi.single j 1 : Point F m)
    (MIPRE.LowDegree.ldEnc h)).coeff (i : ℕ) = 0
  refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hi)
  exact le_trans (MIPRE.LowDegree.natDegree_lineRestrict_single_le u₀ j _)
    (MIPRE.LowDegree.degreeOf_ldEnc_le h j)

/-- **The degree computation of `lem:qld-axis-degree`**: a legal axis answer convolved with the
expansion's line outcome has degree at most `d`, for `d >= 1`. -/
theorem degLE_hatLine_outcome {n : ℕ} (hd : 1 ≤ d) (u₀ : Point F m) (j : Fin m) (hh : Anc F m)
    (a : Answer F m d) (hne : ∀ g : LinePoly F (m * d), a ≠ .dpoly g) :
    DegLE (rdLine n a
      + lineCoeffs n u₀ (Pi.single j 1 : Point F m) (MIPRE.LowDegree.ldEnc hh)) d :=
  DegLE.add (degLE_rdLine a hne) ((degLE_lineCoeffs_aline u₀ j hh).mono hd)

end AxisDegree

/-! ## The support half of `lem:qld-axis-degree`

The degree computation above says what an outcome built from a *legal* axis answer looks like. The
support claim is that the expanded axis-line measurement has no element anywhere else, and that is
false for an arbitrary strategy: a `dpoly` answer to an axis question is rejected by the decider but
still has a measurement element, whose outcome has degree up to `m d`. For a strategy with
`LegalSupport` --- which `legalizeStrat` provides at no cost --- it is true and exact: every element
of the strategy's factor sits on a legal `apoly` answer, of degree at most `d`, and every element of
the ancilla's factor sits on a restriction of the multilinear encoding, of degree at most `1`. The
padded line measurement inherits it through `degLE_padCombine_aline`. -/

section AxisSupport

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {hm : m ∣ Fintype.card F}

/-- **The strategy's axis-line reading of a legally supported strategy is supported on degree at
most `d`.** -/
theorem lineAnsPOVM_aline_eq_zero_of_not_degLE {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] {n : ℕ} {S : Question F m → POVMIn (Answer F m d) R}
    (hleg : LegalSupport S) (W : Bas) (c : Content F m) {f : LinePoly F n} (hf : ¬ DegLE f d) :
    (lineAnsPOVM n hm S (.aline W) c).op f = 0 := by
  rw [lineAnsPOVM, POVMIn.map_op]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hfa : rdLine n a = f := (Finset.mem_filter.mp ha).2
  by_cases hok : (c.question hm (.aline W)).fmtOk a = true
  · exfalso
    apply hf
    obtain ⟨p, rfl⟩ := eq_apoly_of_fmtOk hok
    rw [← hfa]
    exact degLE_padLine p
  · exact hleg _ _ (Bool.eq_false_iff.mpr hok)

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [PartialOrder R]
  [StarOrderedRing R] [StarProper R]

/-- **The support half of `lem:qld-axis-degree`, at the expanded measurement**: for `d ≥ 1` and a
legally supported strategy, the expanded axis-parallel line measurement has no element off the
polynomials of degree at most `d`. -/
theorem hatLinePOVM_aline_eq_zero_of_not_degLE (hd : 1 ≤ d) {n : ℕ}
    {S : Question F m → POVMIn (Answer F m d) R} (hleg : LegalSupport S) (W : Bas)
    (c : Content F m) {f : LinePoly F n} (hf : ¬ DegLE f d) :
    (hatLinePOVM n hm S W (.aline W) (abaseOf hm W) (dirOf hm) c).op f = 0 := by
  rw [hatLinePOVM, POVMIn.map_op]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpf : p.1 + p.2 = f := (Finset.mem_filter.mp hp).2
  rw [kronIn_op]
  by_cases h1 : DegLE p.1 d
  · have h2 : ¬ DegLE p.2 1 := fun h2 => hf (hpf ▸ DegLE.add h1 (h2.mono hd))
    have hanc : ((synLinePOVM n W (abaseOf hm W c) (dirOf hm c)).mats p.2).val = 0 := by
      rw [synLinePOVM, synOfPOVM_mats, MIPRE.Weyl.synOf]
      refine Finset.sum_eq_zero fun h hh => ?_
      exfalso
      apply h2
      rw [← (Finset.mem_filter.mp hh).2]
      exact degLE_lineCoeffs_aline (abaseOf hm W c) (MIPRE.LIDT.CL.chi hm c.s) h
    rw [hanc, smulKron_zero_right]
  · rw [lineAnsPOVM_aline_eq_zero_of_not_degLE hleg W c h1, smulKron_zero_left]

/-- The same, for the axis-parallel presentation's line measurement. -/
theorem lineMats_aPres_eq_zero_of_not_degLE (hd : 1 ≤ d)
    {S : Question F m → POVMIn (Answer F m d) R} (hleg : LegalSupport S) (W : Bas)
    (c : Content F m) {f : LinePoly F (m * d)} (hf : ¬ DegLE f d) :
    (aPres hm W).lineMats d S c f = 0 :=
  hatLinePOVM_aline_eq_zero_of_not_degLE hd hleg W c hf

/-- **The support half of `lem:qld-axis-degree`, at the padded line measurement**: on an
axis-parallel padded line, the padded line measurement of a legally supported strategy has no
element off the polynomials of degree at most `d`. This is what makes its outcome a legal answer to
an axis-parallel line question of the seeded test at `(q, 4m, d, 1)`. -/
theorem padLineMats_aline_eq_zero_of_not_degLE (hm4 : 4 * m ∣ Fintype.card F) (hd : 1 ≤ d)
    {S : Question F m → POVMIn (Answer F m d) R} (hleg : LegalSupport S) (P : LPData F (4 * m))
    {f : LinePoly F (m * d + 1)} (hf : ¬ DegLE f d) :
    padLineMats hm4 .aline (aPres hm .X) (aPres hm .Z) S P f = 0 := by
  rw [padLineMats]
  refine smul_eq_zero_of_right _
    (Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun q hq => ?_)
  have hqf : padCombine hm4 hm .aline d P e.1 e.2 q = f := (Finset.mem_filter.mp hq).2
  rw [pasteLine]
  by_cases hX : DegLE q.1 d
  · have hZ : ¬ DegLE q.2 d := fun hZ =>
      hf (hqf ▸ degLE_padCombine_aline hm4 hm hd P e.1 e.2 q hX hZ)
    rw [lineMats_aPres_eq_zero_of_not_degLE hd hleg .Z _ hZ, mul_zero, zero_mul]
  · rw [lineMats_aPres_eq_zero_of_not_degLE hd hleg .X _ hX, zero_mul, zero_mul]

end AxisSupport

/-! ## The consistency bound -/

section Main

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ] {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
  {ε : ℝ}

set_option maxHeartbeats 1600000 in
/-- **`lem:qld-padded-lines`, the consistency bound.** On the padded line-point law, at every padded
seed and line type, the first player's combined point measurement --- the sandwich of the expanded
point measurements, read along `(alpha, beta)` at the sampled point --- agrees in the expanded
model `M.reg (Anc F m)` with the second player's pasted line measurement coarse-grained by the
combining map, up to `m^2 * delta_P`.

The proof is the coarse-graining step and then the two domination lemmas: agreement only increases
under a common coarse-graining, the padded law is at most `m^2` times the product law
(`avgSub_le_mul_avgAll`), and `(alpha, beta)` is uniform and independent of both sublines
(`avgSubAB_le_of_forall`). The paper's Claims 17-1 to 17-3 are not used; see
`reports/padded-lines-product-law.md`. -/
theorem padded_lines_consistency (hm4 : 4 * m ∣ Fintype.card F) (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε)
    (hPA : ∀ q, IsPVMIn (PA q).op) (hPB : ∀ q, IsPVMIn (PB q).op)
    (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    (hfacX : FactorsX PX) (hfacZ : FactorsZ PZ)
    (hX1 : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ f : LinePoly F (m * d),
        (M.reg (Anc F m)).xSqNorm (PX.lineMats d PA c f) (PX.lineMats d PB c f) ≤ 172 * ε)
    (hX2 : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ a : F,
        (M.reg (Anc F m)).xSqNorm (hatMats PA .X (c.pt .X) a) (PX.lineEvalMats d PB c a)
          ≤ 172 * ε)
    (hZ2 : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ b : F,
        (M.reg (Anc F m)).xSqNorm (hatMats PA .Z (c.pt .Z) b) (PZ.lineEvalMats d PB c b)
          ≤ 172 * ε)
    {εc : ℝ} (hcoll : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
      collProb PX d c ≤ εc) (ty : CL.Ty) (s : F) :
    1 - avgSubAB hm4 hm ty s (fun a b cX cZ =>
          ∑ v : F, (M.reg (Anc F m)).bornProb
            (ptComb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt)) a b v)
            (lineComb PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) a b v))
      ≤ (m : ℝ) * (m : ℝ) * deltaPairs ε εc := by
  classical
  set N := M.reg (Anc F m) with hN
  have hbound := pairs_of_lines_prod_of_items hM hfail hPA hPB PX PZ hfacX hfacZ hX1 hX2 hZ2 hcoll
  have hunit : ‖N.ψ‖ = 1 := hatVec_unit hM
  -- the first player's sandwich is a POVM
  have hQnn : ∀ (p : LPData F m × LPData F m) (r : F × F),
      0 ≤ sand (hatMats PA .X p.1.pt) (hatMats PA .Z p.2.pt) r := fun p r => by
    rw [(isPVM_hatMats hPA .X p.1.pt).sand_eq_gram (isPVM_hatMats hPA .Z p.2.pt)]
    exact star_mul_self_nonneg _
  have hQsum : ∀ p : LPData F m × LPData F m,
      ∑ r : F × F, sand (hatMats PA .X p.1.pt) (hatMats PA .Z p.2.pt) r = 1 := fun p =>
    (isPVM_hatMats hPA .X p.1.pt).sum_sand (isPVM_hatMats hPA .Z p.2.pt)
  -- the product-law bound on the fine agreement, `pasteFib` being the filter sum by definition
  have hfineb : 1 - avgAll (fun cX : LPData F m => avgAll fun cZ : LPData F m =>
        ∑ r : F × F, N.bornProb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt) r)
          (pasteFib PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) r))
      ≤ deltaPairs ε εc := by
    rw [avgAll_prod_eq_uniform]
    exact hbound
  -- every fine agreement is at most one
  have hfine1 : ∀ p : LPData F m × LPData F m,
      (∑ r : F × F, N.bornProb (sand (hatMats PA .X p.1.pt) (hatMats PA .Z p.2.pt) r)
        (pasteFib PX PZ d PB (pairCX p) (pairCZ p) r)) ≤ 1 := fun p =>
    sum_bornProb_diag_le_one (ι := F × F) hunit _ _ (hQnn p)
      (fun r => posSemidef_pasteFib hPB PX PZ (pairCX p) (pairCZ p) r) (hQsum p)
      (sum_pasteFib hPB PX PZ (pairCX p) (pairCZ p))
  -- coarse-graining only increases agreement
  have hcoarse : ∀ (a b : F) (p : LPData F m × LPData F m),
      (∑ r : F × F, N.bornProb (sand (hatMats PA .X p.1.pt) (hatMats PA .Z p.2.pt) r)
          (pasteFib PX PZ d PB (pairCX p) (pairCZ p) r))
        ≤ ∑ v : F, N.bornProb (ptComb (sand (hatMats PA .X p.1.pt) (hatMats PA .Z p.2.pt)) a b v)
            (lineComb PX PZ d PB (pairCX p) (pairCZ p) a b v) := by
    intro a b p
    refine le_trans (sum_bornProb_le_fibre (ι := F × F) (κ := F) N _
      (pasteFib PX PZ d PB (pairCX p) (pairCZ p)) (hQnn p)
      (fun r => posSemidef_pasteFib hPB PX PZ _ _ r)
      (fun r : F × F => a * r.1 + b * r.2)) (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    rw [ptComb, lineComb_eq_sum_pasteFib]
  -- the deficit of the fine agreement, on the product law
  have hinner : ∀ cX : LPData F m,
      avgAll (fun cZ : LPData F m => 1 - ∑ r : F × F,
          N.bornProb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt) r)
            (pasteFib PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) r))
        = 1 - avgAll (fun cZ : LPData F m => ∑ r : F × F,
          N.bornProb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt) r)
            (pasteFib PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) r)) := fun cX => by
    rw [avgAll_sub (fun _ : LPData F m => (1 : ℝ)), avgAll_one]
  have houter : avgAll (fun cX : LPData F m => avgAll fun cZ : LPData F m =>
        1 - ∑ r : F × F, N.bornProb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt) r)
          (pasteFib PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) r))
      = 1 - avgAll (fun cX : LPData F m => avgAll fun cZ : LPData F m =>
        ∑ r : F × F, N.bornProb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt) r)
          (pasteFib PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) r)) := by
    rw [congrArg avgAll (funext hinner), avgAll_sub (fun _ : LPData F m => (1 : ℝ)), avgAll_one]
  -- the padded law, at each fixed `(alpha, beta)`
  have hstep : ∀ a b : F, avgSub hm4 hm ty s (fun cX cZ =>
        1 - ∑ v : F, N.bornProb (ptComb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt)) a b v)
          (lineComb PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) a b v))
      ≤ (m : ℝ) * (m : ℝ) * deltaPairs ε εc := by
    intro a b
    refine le_trans (avgSub_mono hm4 hm ty s (g' := fun cX cZ =>
      1 - ∑ r : F × F, N.bornProb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt) r)
        (pasteFib PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) r)) fun cX cZ => by
      have h := hcoarse a b (cX, cZ)
      linarith) ?_
    refine le_trans (avgSub_le_mul_avgAll hm4 hm ty s fun cX cZ => by
      have h := hfine1 (cX, cZ)
      linarith) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [houter]
    linarith [hfineb]
  -- and back to the joint law
  have hsub := avgSubAB_sub hm4 hm ty s (fun _ _ _ _ => (1 : ℝ))
    (fun (a b : F) (cX cZ : LPData F m) => ∑ v : F,
      N.bornProb (ptComb (sand (hatMats PA .X cX.pt) (hatMats PA .Z cZ.pt)) a b v)
        (lineComb PX PZ d PB (pairCX (cX, cZ)) (pairCZ (cX, cZ)) a b v))
  rw [avgSubAB_one] at hsub
  have hle := avgSubAB_le_of_forall hm4 hm ty s hstep
  linarith [hsub, hle]

/-! ### The other register version

The paper's `lem:qld-4-13` asserts the relation in both orientations. The second is the first
applied to the exchanged model `M.swap`, with the two strategies exchanged, read back through
`hatVec_swapVec_xSqNorm` and `hatVec_swapVec_bornProb` --- the route `Swap.lean` takes for the
expansion stage's point items. The two mirrored inputs are `lem:qld-expanded-lines`' second item
with the players exchanged. -/

set_option maxHeartbeats 1600000 in
/-- **`lem:qld-padded-lines`, the consistency bound in the other register version**: the first
player's pasted line measurement against the second player's combined point measurement, in the
expanded model. -/
theorem padded_lines_consistency_swap (hm4 : 4 * m ∣ Fintype.card F) (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε)
    (hPA : ∀ q, IsPVMIn (PA q).op) (hPB : ∀ q, IsPVMIn (PB q).op)
    (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    (hfacX : FactorsX PX) (hfacZ : FactorsZ PZ)
    (hX1 : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ f : LinePoly F (m * d),
        (M.reg (Anc F m)).xSqNorm (PX.lineMats d PA c f) (PX.lineMats d PB c f) ≤ 172 * ε)
    (hX2' : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ a : F,
        (M.reg (Anc F m)).xSqNorm (PX.lineEvalMats d PA c a) (hatMats PB .X (c.pt .X) a)
          ≤ 172 * ε)
    (hZ2' : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ b : F,
        (M.reg (Anc F m)).xSqNorm (PZ.lineEvalMats d PA c b) (hatMats PB .Z (c.pt .Z) b)
          ≤ 172 * ε)
    {εc : ℝ} (hcoll : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
      collProb PX d c ≤ εc) (ty : CL.Ty) (s : F) :
    1 - avgSubAB hm4 hm ty s (fun a b cX cZ =>
          ∑ v : F, (M.reg (Anc F m)).bornProb
            (lineComb PX PZ d PA (pairCX (cX, cZ)) (pairCZ (cX, cZ)) a b v)
            (ptComb (sand (hatMats PB .X cX.pt) (hatMats PB .Z cZ.pt)) a b v))
      ≤ (m : ℝ) * (m : ℝ) * deltaPairs ε εc := by
  classical
  -- the three inputs, in the exchanged model
  have hX1sw : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ f : LinePoly F (m * d),
      (M.swap.reg (Anc F m)).xSqNorm (PX.lineMats d PB c f) (PX.lineMats d PA c f)
        ≤ 172 * ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ =>
      congrArg (fun t : ℝ => (Fintype.card (Content F m) : ℝ)⁻¹ * t)
        (Finset.sum_congr rfl fun f _ => ?_))) hX1
    exact hatVec_swapVec_xSqNorm M _ _
  have hX2sw : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ a : F,
      (M.swap.reg (Anc F m)).xSqNorm (hatMats PB .X (c.pt .X) a) (PX.lineEvalMats d PA c a)
        ≤ 172 * ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ =>
      congrArg (fun t : ℝ => (Fintype.card (Content F m) : ℝ)⁻¹ * t)
        (Finset.sum_congr rfl fun a _ => ?_))) hX2'
    exact hatVec_swapVec_xSqNorm M _ _
  have hZ2sw : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ b : F,
      (M.swap.reg (Anc F m)).xSqNorm (hatMats PB .Z (c.pt .Z) b) (PZ.lineEvalMats d PA c b)
        ≤ 172 * ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ =>
      congrArg (fun t : ℝ => (Fintype.card (Content F m) : ℝ)⁻¹ * t)
        (Finset.sum_congr rfl fun b _ => ?_))) hZ2'
    exact hatVec_swapVec_xSqNorm M _ _
  have hb := padded_lines_consistency (M := M.swap) (PA := PB) (PB := PA) hm4 (swapVec_unit hM)
    (povmValue_swapped_le hfail) hPB hPA PX PZ hfacX hfacZ hX1sw hX2sw hZ2sw hcoll ty s
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => 1 - t) ?_)) hb
  refine congrArg (avgSubAB hm4 hm ty s) ?_
  funext a b cX cZ
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (hatVec_swapVec_bornProb M _ _).symm

end Main

end MIPRE.QLD

end
end


