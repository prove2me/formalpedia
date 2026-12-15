-- Prove2me | Definitions.hex_13.hex_c5.Def_NCTBatch186
-- name    : NCTBatch186
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:40:38.291579+00:00
-- url     : https://prove2.me/theorems/13c545e6-5c20-59a9-baa6-e1a25c509382
-- title:
--   Consistency estimates from independent line and point questions
-- statement:
--   Two independent line and point samples allow comparison of the same observable through different questions. The resulting inequalities control the self-consistency error of the Pauli measurements.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/Pulling.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.Product.

import Definitions.hex_2b.hex_4a.Def_NCTBatch175
import Definitions.hex_68.hex_d5.Def_NCTBatch178
import Definitions.hex_aa.hex_c7.Def_NCTBatch115

/- MIPRE.Background.QLD.Product -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# A content, and a product of two independent line-point pairs

`lem:qld-pairs-of-lines` is proved on the Pauli basis test's own question distribution: one
`Content`, carrying both sides' points but a **single** seed and a **single** raw direction, so the
`X` line and the `Z` line it presents are not independent. `lem:qld-padded-lines` needs the same
conclusion on a **product** of two independent line-point laws, which is what `lem:qld-sublines`
delivers.

The transfer is available, and the reason is worth stating before the machinery: **no hypothesis of
the pasting lemma involves both lines.** Each marginal consistency involves one line and the two
points; the fine self-consistency and the collision term involve one line only. So the only laws
that have to agree are

* one side's line-point data on its own,
* one side's line-point data together with the *other side's point*,
* the two points.

and each of those has the same law under a content as under a product, because a content's two
points and its seed and raw direction are independent and uniform. This file says that three times,
and each proof is one line on top of `MIPRE.avg_comp_equiv_fst`: exhibit the splitting of each
sample space that isolates the part the quantity depends on, and the marginals match.

What the file does *not* claim is that the two laws agree on anything involving both lines --- they
do not, and that is the content of the paper's restriction to product distributions.

## In a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The laws and splittings are
unchanged; the operator statements read the strategies as families of projective measurements
`PA`, `PB` in the players' algebras and the expanded state as the model `M.reg (Anc F m)`, as
`MIPRE/Background/QLD/Lines.lean` does. The joint point measurement indexed by the pair of points is
`combined_points_pts_dilated`, built with `BipartiteModel.exists_projective_joint` on the model of
the dilation (`extHat`); `combined_points_pts` is its agreement form in the expanded model, and the
product form of the pairs-of-lines lemma from the game (`pairs_of_lines_prod_of_items`) is an
agreement bound of the sandwich there, the dilation being kept inside its proof. Every constant is
the matrix statement's.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LIDT.CL
open scoped Kronecker ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [NeZero m]

/-! ## Reading a content as line-point data, and back -/

/-- The `X`-side line-point data a content carries: its `X` point, its seed, its raw direction. -/
def Content.lpX (c : Content F m) : LPData F m := ⟨c.uX, c.s, c.v⟩

/-- The `Z`-side line-point data a content carries: the **same** seed and raw direction, with the
`Z` point. That sharing is exactly why a content is not a product of two independent line-point
pairs. -/
def Content.lpZ (c : Content F m) : LPData F m := ⟨c.uZ, c.s, c.v⟩

/-- A content assembled from `X`-side line-point data and a `Z` point. The probe registers are
irrelevant to every line quantity, so they are set to zero. -/
def ofLPX (d : LPData F m) (uZ : Point F m) : Content F m := ⟨d.pt, uZ, d.s, d.raw, 0, 0⟩

/-- A content assembled from `Z`-side line-point data and an `X` point. -/
def ofLPZ (d : LPData F m) (uX : Point F m) : Content F m := ⟨uX, d.pt, d.s, d.raw, 0, 0⟩

@[simp] theorem lpX_ofLPX (d : LPData F m) (uZ : Point F m) : (ofLPX d uZ).lpX = d := rfl
@[simp] theorem lpZ_ofLPZ (d : LPData F m) (uX : Point F m) : (ofLPZ d uX).lpZ = d := rfl
@[simp] theorem uZ_ofLPX (d : LPData F m) (uZ : Point F m) : (ofLPX d uZ).uZ = uZ := rfl
@[simp] theorem uX_ofLPX (d : LPData F m) (uZ : Point F m) : (ofLPX d uZ).uX = d.pt := rfl
@[simp] theorem uX_ofLPZ (d : LPData F m) (uX : Point F m) : (ofLPZ d uX).uX = uX := rfl
@[simp] theorem uZ_ofLPZ (d : LPData F m) (uX : Point F m) : (ofLPZ d uX).uZ = d.pt := rfl

/-! ## The three splittings, on each of the two sample spaces

Each pair of equivalences isolates the same part of the sample --- the part a hypothesis of the
pasting lemma can depend on --- on the content side and on the product side. `avg_comp_equiv_fst`
then says both uniform averages equal the uniform average over that part. -/

/-- A content splits as (its `X` data, its `Z` point) and its probes. -/
def contentSplitX : Content F m ≃ (LPData F m × Point F m) × (F × F) where
  toFun c := ((c.lpX, c.uZ), (c.rX, c.rZ))
  invFun p := ⟨p.1.1.pt, p.1.2, p.1.1.s, p.1.1.raw, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A pair of line-point data splits as (the `X` one, the `Z` one's point) and the `Z` one's line. -/
def pairSplitX : LPData F m × LPData F m ≃ (LPData F m × Point F m) × (F × Point F m) where
  toFun p := ((p.1, p.2.pt), (p.2.s, p.2.raw))
  invFun q := (q.1.1, ⟨q.1.2, q.2.1, q.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The mirror of `contentSplitX`. -/
def contentSplitZ : Content F m ≃ (LPData F m × Point F m) × (F × F) where
  toFun c := ((c.lpZ, c.uX), (c.rX, c.rZ))
  invFun p := ⟨p.1.2, p.1.1.pt, p.1.1.s, p.1.1.raw, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The mirror of `pairSplitX`. -/
def pairSplitZ : LPData F m × LPData F m ≃ (LPData F m × Point F m) × (F × Point F m) where
  toFun p := ((p.2, p.1.pt), (p.1.s, p.1.raw))
  invFun q := (⟨q.1.2, q.2.1, q.2.2⟩, q.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A content splits as its two points and everything else. -/
def contentSplitPts :
    Content F m ≃ (Point F m × Point F m) × (F × Point F m × F × F) where
  toFun c := ((c.uX, c.uZ), (c.s, c.v, c.rX, c.rZ))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A pair of line-point data splits as its two points and the two lines. -/
def pairSplitPts : LPData F m × LPData F m
    ≃ (Point F m × Point F m) × ((F × Point F m) × (F × Point F m)) where
  toFun p := ((p.1.pt, p.2.pt), ((p.1.s, p.1.raw), (p.2.s, p.2.raw)))
  invFun q := (⟨q.1.1, q.2.1.1, q.2.1.2⟩, ⟨q.1.2, q.2.2.1, q.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## The three laws that agree -/

/-- **One side's data together with the other side's point has the same law under a content as
under a product.** The `X` version: every marginal consistency and every collision term of the
pasting lemma at the `X` line is a quantity of this shape. -/
theorem avg_content_eq_pair_X (H : LPData F m → Point F m → ℝ) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * H c.lpX c.uZ
      = ∑ p : LPData F m × LPData F m,
          (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * H p.1 p.2.pt :=
  (avg_comp_equiv_fst contentSplitX (fun q => H q.1 q.2)).trans
    (avg_comp_equiv_fst pairSplitX (fun q => H q.1 q.2)).symm

/-- The `Z` version. -/
theorem avg_content_eq_pair_Z (H : LPData F m → Point F m → ℝ) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * H c.lpZ c.uX
      = ∑ p : LPData F m × LPData F m,
          (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * H p.2 p.1.pt :=
  (avg_comp_equiv_fst contentSplitZ (fun q => H q.1 q.2)).trans
    (avg_comp_equiv_fst pairSplitZ (fun q => H q.1 q.2)).symm

/-- **The two points have the same law under a content as under a product.** This is what carries
the combined point measurement's consistency across. -/
theorem avg_content_eq_pair_pts (H : Point F m → Point F m → ℝ) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * H c.uX c.uZ
      = ∑ p : LPData F m × LPData F m,
          (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * H p.1.pt p.2.pt :=
  (avg_comp_equiv_fst contentSplitPts (fun q => H q.1 q.2)).trans
    (avg_comp_equiv_fst pairSplitPts (fun q => H q.1 q.2)).symm

/-- One side's data on its own, as the special case that ignores the other side's point. -/
theorem avg_content_eq_pair_X' (H : LPData F m → ℝ) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * H c.lpX
      = ∑ p : LPData F m × LPData F m,
          (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * H p.1 :=
  avg_content_eq_pair_X (fun d _ => H d)

theorem avg_content_eq_pair_Z' (H : LPData F m → ℝ) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * H c.lpZ
      = ∑ p : LPData F m × LPData F m,
          (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * H p.2 :=
  avg_content_eq_pair_Z (fun d _ => H d)

/-! ## The change of variables, at the product

`MIPRE.QLD.sum_shift_gen` (in `Lines.lean`, where the content instance of it lives) needs only a
finite sample space, a shift action on it, and a direction the shift does not move. So it applies to a
*pair* of line-point data with the shift acting on the `X` side only, which is what the product form
of the pasting lemma's collision term needs; all that is required here is the action and its three
properties.
-/


/-! ### The shift on a pair, and what it leaves alone -/

variable [Algebra (ZMod 2) F] {hm : m ∣ Fintype.card F}

/-- The shift on a pair of line-point data: move the `X` side's point, leave the `Z` side alone. -/
def pairShift (w : Point F m) (p : LPData F m × LPData F m) : LPData F m × LPData F m :=
  (⟨p.1.pt + w, p.1.s, p.1.raw⟩, p.2)

/-- The `X` line's direction, read off a pair through the content the `X` side presents. -/
def pairDirX (PX : LinePres F m hm .X) (p : LPData F m × LPData F m) : Point F m :=
  PX.dir (ofLPX p.1 p.2.pt)

/-- Shifting the pair shifts the `X` side's content, which is what the `LinePres` invariances are
stated about. -/
theorem ofLPX_pairShift (w : Point F m) (p : LPData F m × LPData F m) :
    ofLPX (pairShift w p).1 (pairShift w p).2.pt
      = Content.shiftPt .X w (ofLPX p.1 p.2.pt) := rfl

/-- The same shift moves the `Z` side's content only in its *other* point, which the `_other`
invariances say changes nothing on the `Z` line. -/
theorem ofLPZ_pairShift (w : Point F m) (p : LPData F m × LPData F m) :
    ofLPZ (pairShift w p).2 (pairShift w p).1.pt
      = Content.shiftPt .X w (ofLPZ p.2 p.1.pt) := rfl

@[simp] theorem pairShift_zero (p : LPData F m × LPData F m) : pairShift 0 p = p := by
  rw [pairShift, add_zero]

theorem pairShift_add (w w' : Point F m) (p : LPData F m × LPData F m) :
    pairShift w' (pairShift w p) = pairShift (w + w') p := by
  rw [pairShift, pairShift, pairShift, add_assoc]

theorem pairDirX_shift (PX : LinePres F m hm .X) (p : LPData F m × LPData F m) (w : Point F m) :
    pairDirX PX (pairShift w p) = pairDirX PX p := by
  rw [pairDirX, pairDirX, ofLPX_pairShift, PX.dir_shift]

/-- **The change of variables at the product**: averaging over pairs is averaging over
(pair, shift), the shift moving the `X` point along the `X` line. -/
theorem sum_pair_shift (PX : LinePres F m hm .X) (g : LPData F m × LPData F m → ℝ) :
    ∑ i : (LPData F m × LPData F m) × F,
        ((Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * (Fintype.card F : ℝ)⁻¹)
          * g (pairShift (i.2 • pairDirX PX i.1) i.1)
      = ∑ p : LPData F m × LPData F m,
          (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * g p :=
  sum_shift_gen pairShift_zero pairShift_add (fun p w => pairDirX_shift PX p w) g

/-! ## `lem:qld-pairs-of-lines`, at a product of two independent line-point pairs

`pairs_of_lines_gen` asks for a content per side and a shift both sides see as a shift of the `X`
point. A pair of line-point data supplies exactly that: each side's content is its own point, seed
and raw direction, with the *other* side's point filled in as the content's other point --- which no
quantity of that side's line depends on --- and `pairShift` moves the `X` point. So the product form
is an instance, with nothing to prove beyond the two `rfl`s below.
-/

/-- The `X`-side content a pair of line-point data presents: the `X` side's own line-point data, with
the `Z` side's point as the content's other point. -/
def pairCX (p : LPData F m × LPData F m) : Content F m := ofLPX p.1 p.2.pt

/-- The `Z`-side content. Its seed and raw direction are the `Z` side's own, independent of the `X`
side's --- which is the whole difference from a single content. -/
def pairCZ (p : LPData F m × LPData F m) : Content F m := ofLPZ p.2 p.1.pt

@[simp] theorem pairDirX_eq (PX : LinePres F m hm .X) (p : LPData F m × LPData F m) :
    pairDirX PX p = PX.dir (pairCX p) := rfl

@[simp] theorem pairCX_pairShift (w : Point F m) (p : LPData F m × LPData F m) :
    pairCX (pairShift w p) = Content.shiftPt .X w (pairCX p) := rfl

@[simp] theorem pairCZ_pairShift (w : Point F m) (p : LPData F m × LPData F m) :
    pairCZ (pairShift w p) = Content.shiftPt .X w (pairCZ p) := rfl

variable {d : ℕ} {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ} {PA : Question F m → POVMIn (Answer F m d) 𝒜}
  {PB : Question F m → POVMIn (Answer F m d) ℬ} {ε : ℝ}

/-! ### The combined point measurement, indexed by the pair of points

`lem:qld-combined-points` is stated over the Pauli basis test's own contents, and the measurement it
produces is indexed by them. Every quantity it is bounded against depends on the content only through
its **two points**, so the same construction runs at the pair of points and gives a measurement that
any sample space carrying two points can use --- in particular a pair of line-point data, where the
content-indexed version would have to be fed contents with zeroed probes and the averages would not
match. -/

theorem sum_uniform_pts :
    ∑ _x : Point F m × Point F m, (Fintype.card (Point F m × Point F m) : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **A quantity of the two points has the same law under a content as under a uniform pair of
points.** -/
theorem avg_content_eq_pts (H : Point F m → Point F m → ℝ) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * H c.uX c.uZ
      = ∑ x : Point F m × Point F m, (Fintype.card (Point F m × Point F m) : ℝ)⁻¹ * H x.1 x.2 :=
  avg_comp_equiv_fst contentSplitPts (fun q => H q.1 q.2)

set_option maxHeartbeats 1600000 in
/-- **`lem:qld-combined-points`, the dilated measurement, indexed by the pair of points.** Verbatim
`combined_points_dilated` with the content replaced by the two points it contributes, which is all
four inputs of the joint-measurement construction (`BipartiteModel.exists_projective_joint`) see:
for each pair of points a projective measurement on the model of the dilation (`extHat`),
compressing to the sandwich at `|inl (0, 0)⟩`, self-consistent and consistent with both ordered
products, at the constants of the content-indexed statement. -/
theorem combined_points_pts_dilated (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε)
    (hPA : ∀ q, IsPVMIn (PA q).op) (hPB : ∀ q, IsPVMIn (PB q).op) :
    ∃ (QA : Point F m × Point F m → F × F →
        Matrix ((F × F) ⊕ (F × F)) ((F × F) ⊕ (F × F)) (Matrix (Anc F m) (Anc F m) 𝒜))
      (QB : Point F m × Point F m → F × F →
        Matrix ((F × F) ⊕ (F × F)) ((F × F) ⊕ (F × F)) (Matrix (Anc F m) (Anc F m) ℬ)),
      (∀ x, IsPVMIn (QA x)) ∧ (∀ x, IsPVMIn (QB x))
      ∧ (∀ x p, QA x p (Sum.inl ((0 : F), (0 : F))) (Sum.inl ((0 : F), (0 : F)))
          = sand (hatMats PA .X x.1) (hatMats PA .Z x.2) p)
      ∧ (∀ x p, QB x p (Sum.inl ((0 : F), (0 : F))) (Sum.inl ((0 : F), (0 : F)))
          = sand (hatMats PB .X x.1) (hatMats PB .Z x.2) p)
      ∧ (∑ x : Point F m × Point F m, (Fintype.card (Point F m × Point F m) : ℝ)⁻¹ *
            ∑ p : F × F, (extHat (F := F) (m := m) M).xSqNorm (QA x p) (QB x p)
          ≤ 2 * deltaQ ε)
      ∧ (∑ x : Point F m × Point F m, (Fintype.card (Point F m × Point F m) : ℝ)⁻¹ *
            ∑ p : F × F, (extHat (F := F) (m := m) M).xSqNorm (QA x p)
              (smulKron (hatMats PB .Z x.2 p.2 * hatMats PB .X x.1 p.1) 1)
          ≤ 4 * deltaQ ε + 115352832 * ε)
      ∧ (∑ x : Point F m × Point F m, (Fintype.card (Point F m × Point F m) : ℝ)⁻¹ *
            ∑ p : F × F, (extHat (F := F) (m := m) M).xSqNorm (QA x p)
              (smulKron (hatMats PB .X x.1 p.1 * hatMats PB .Z x.2 p.2) 1)
          ≤ 4 * deltaQ ε + 461411328 * ε) := by
  classical
  obtain ⟨QA, QB, hQA, hQB, hkA, hkB, h1, h2, h3⟩ :=
    (M.reg (Anc F m)).exists_projective_joint (A := F) (ι := Point F m × Point F m)
      (w := fun _ : Point F m × Point F m => (Fintype.card (Point F m × Point F m) : ℝ)⁻¹)
      (fun _ => by positivity) sum_uniform_pts (hatVec_unit hM) ((0 : F), (0 : F))
      (X := fun x : Point F m × Point F m => hatMats PA .X x.1)
      (Z := fun x : Point F m × Point F m => hatMats PA .Z x.2)
      (X' := fun x : Point F m × Point F m => hatMats PB .X x.1)
      (Z' := fun x : Point F m × Point F m => hatMats PB .Z x.2)
      (fun x => isPVM_hatMats hPA .X x.1) (fun x => isPVM_hatMats hPA .Z x.2)
      (fun x => isPVM_hatMats hPB .X x.1) (fun x => isPVM_hatMats hPB .Z x.2)
      (cA := 57676416 * ε) (cB := 57676416 * ε) (α := 172 * ε) (β := 172 * ε)
      (le_trans (le_of_eq (avg_content_eq_pts (F := F) (m := m) fun x z =>
        ∑ p : F × F, (M.reg (Anc F m)).stateSqNorm (hatComm PA x z p.1 p.2)).symm)
        (sum_content_hatComm_le (PB := PB) hM hPA hfail))
      (le_trans (le_of_eq (avg_content_eq_pts (F := F) (m := m) fun x z =>
        ∑ p : F × F, (M.reg (Anc F m)).swap.stateSqNorm (hatComm PB x z p.1 p.2)).symm)
        (sum_content_hatComm_le_B (PA := PA) hM hPB hfail))
      (le_trans (le_of_eq (avg_content_eq_pts (F := F) (m := m) fun x _ =>
        ∑ a : F, (M.reg (Anc F m)).xSqNorm (hatMats PA .X x a) (hatMats PB .X x a)).symm)
        (sum_content_hatMats_consistency (PB := PB) hM hfail .X))
      (le_trans (le_of_eq (avg_content_eq_pts (F := F) (m := m) fun _ z =>
        ∑ b : F, (M.reg (Anc F m)).xSqNorm (hatMats PA .Z z b) (hatMats PB .Z z b)).symm)
        (sum_content_hatMats_consistency (PB := PB) hM hfail .Z))
  refine ⟨QA, QB, hQA, hQB, hkA, hkB, ?_, ?_, ?_⟩
  · rw [← deltaQ_eq]; exact h1
  · rw [← deltaQ_eq, show (115352832 : ℝ) * ε = 2 * (57676416 * ε) from by ring]; exact h2
  · rw [← deltaQ_eq, show (461411328 : ℝ) * ε = 8 * (57676416 * ε) from by ring]; exact h3

/-- **`lem:qld-combined-points`, indexed by the pair of points**, as agreement bounds of the
sandwiches in the expanded model: `combined_points` with the content replaced by the two points it
contributes, every quantity there depending on the content only through them
(`avg_content_eq_pts`). The dilated measurement indexed by the pair of points is
`combined_points_pts_dilated`. -/
theorem combined_points_pts (hM : ‖M.ψ‖ = 1) (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε)
    (hPA : ∀ q, IsPVMIn (PA q).op) (hPB : ∀ q, IsPVMIn (PB q).op) :
    (1 - ∑ x : Point F m × Point F m, (Fintype.card (Point F m × Point F m) : ℝ)⁻¹ *
        ∑ p : F × F, (M.reg (Anc F m)).bornProb (sand (hatMats PA .X x.1) (hatMats PA .Z x.2) p)
          (sand (hatMats PB .X x.1) (hatMats PB .Z x.2) p)
        ≤ deltaQ ε)
      ∧ (1 - ∑ x : Point F m × Point F m, (Fintype.card (Point F m × Point F m) : ℝ)⁻¹ *
          ∑ p : F × F, (M.reg (Anc F m)).bornProb (sand (hatMats PA .X x.1) (hatMats PA .Z x.2) p)
            (hatMats PB .Z x.2 p.2 * hatMats PB .X x.1 p.1)
          ≤ (4 * deltaQ ε + 115352832 * ε) / 2)
      ∧ (1 - ∑ x : Point F m × Point F m, (Fintype.card (Point F m × Point F m) : ℝ)⁻¹ *
          ∑ p : F × F, (M.reg (Anc F m)).bornProb (sand (hatMats PA .X x.1) (hatMats PA .Z x.2) p)
            (hatMats PB .X x.1 p.1 * hatMats PB .Z x.2 p.2)
          ≤ (4 * deltaQ ε + 461411328 * ε) / 2) := by
  obtain ⟨h1, h2, h3⟩ := combined_points (PA := PA) (PB := PB) hM hfail hPA hPB
  refine ⟨le_trans (le_of_eq (congrArg (fun t : ℝ => 1 - t) (avg_content_eq_pts (F := F) (m := m)
      fun x z => ∑ p : F × F, (M.reg (Anc F m)).bornProb
        (sand (hatMats PA .X x) (hatMats PA .Z z) p)
        (sand (hatMats PB .X x) (hatMats PB .Z z) p)).symm)) h1,
    le_trans (le_of_eq (congrArg (fun t : ℝ => 1 - t) (avg_content_eq_pts (F := F) (m := m)
      fun x z => ∑ p : F × F, (M.reg (Anc F m)).bornProb
        (sand (hatMats PA .X x) (hatMats PA .Z z) p)
        (hatMats PB .Z z p.2 * hatMats PB .X x p.1)).symm)) h2,
    le_trans (le_of_eq (congrArg (fun t : ℝ => 1 - t) (avg_content_eq_pts (F := F) (m := m)
      fun x z => ∑ p : F × F, (M.reg (Anc F m)).bornProb
        (sand (hatMats PA .X x) (hatMats PA .Z z) p)
        (hatMats PB .X x p.1 * hatMats PB .Z z p.2)).symm)) h3⟩

/-- **`lem:qld-pairs-of-lines`, on a product of two independent line-point laws.** The instance of
`pairs_of_lines_gen` at `kX = pairCX`, `kZ = pairCZ`, `sh = pairShift`: this is the form
`lem:qld-padded-lines` needs, where the `X` line and the `Z` line are drawn independently. -/
theorem pairs_of_lines_prod (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    {QA : LPData F m × LPData F m → F × F →
      Matrix ((F × F) ⊕ (F × F)) ((F × F) ⊕ (F × F)) (Matrix (Anc F m) (Anc F m) 𝒜)}
    (hQA : ∀ p, IsPVMIn (QA p)) (hM : ‖M.ψ‖ = 1)
    (hPA : ∀ q, IsPVMIn (PA q).op) (hPB : ∀ q, IsPVMIn (PB q).op) {δ η εc : ℝ}
    (hmargX : ∑ p : LPData F m × LPData F m,
        (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * ∑ x : F,
          (extHat (F := F) (m := m) M).xSqNorm (∑ q : F, QA p (x, q))
            (smulKron (PX.lineEvalMats d PB (pairCX p) x) 1) ≤ δ)
    (hmargZ : ∑ p : LPData F m × LPData F m,
        (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * ∑ b : F,
          (extHat (F := F) (m := m) M).xSqNorm (∑ q : F, QA p (q, b))
            (smulKron (PZ.lineEvalMats d PB (pairCZ p) b) 1) ≤ δ)
    (hselfX : ∑ p : LPData F m × LPData F m,
        (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
          ∑ f : LinePoly F (m * d), (M.reg (Anc F m)).xSqNorm
            (PX.lineMats d PA (pairCX p) f) (PX.lineMats d PB (pairCX p) f) ≤ η)
    (hcoll : ∑ p : LPData F m × LPData F m,
        (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * collProb PX d (pairCX p) ≤ εc) :
    1 - ∑ p : LPData F m × LPData F m,
        (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * ∑ r : F × F,
          (extHat (F := F) (m := m) M).bornProb (QA p r)
            (smulKron (∑ q ∈ univ.filter fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
                LinePoly.eval q.1 (PX.param (pairCX p)) = r.1
                  ∧ LinePoly.eval q.2 (PZ.param (pairCZ p)) = r.2,
              pasteLine PX PZ d PB (pairCX p) (pairCZ p) q) 1)
      ≤ δ / 2 + Real.sqrt (δ / 2) + Real.sqrt (32 * δ + 4 * Real.sqrt η + 2 * εc) :=
  pairs_of_lines_gen PX PZ pairCX pairCZ (sh := pairShift) pairShift_zero pairShift_add
    pairCX_pairShift pairCZ_pairShift hQA hM hPA hPB hmargX hmargZ hselfX hcoll

/-! ## The line data of one side factors through that side's line-point data

Every quantity of the `X` line --- the measurement, the parameter, the collision probability ---
reads the content only through its `X` point, its seed and its raw direction, which is exactly
`Content.lpX`. Saying so once is what lets a content-level bound be read as a bound on the product,
through `avg_content_eq_pair_X`: the two laws agree on quantities of `(lpX, uZ)`, and this is the
proof that the quantities in question are of that shape.

The hypothesis is the three data a `LinePres` carries. Both line presentations satisfy it by `rfl`:
`dirOf` and `ddirOf` read the seed and the raw direction, the base point is the canonical
representative of the side's own point, and `Content.question` at a line type reads nothing else. -/

section Factor

/-- `PX` reads the content only through its `X` line-point data. -/
def FactorsX (PX : LinePres F m hm .X) : Prop :=
  ∀ (c : Content F m) (u : Point F m),
    PX.base (ofLPX c.lpX u) = PX.base c ∧ PX.dir (ofLPX c.lpX u) = PX.dir c
      ∧ (ofLPX c.lpX u).question hm PX.ty = c.question hm PX.ty

/-- `PZ` reads the content only through its `Z` line-point data. -/
def FactorsZ (PZ : LinePres F m hm .Z) : Prop :=
  ∀ (c : Content F m) (u : Point F m),
    PZ.base (ofLPZ c.lpZ u) = PZ.base c ∧ PZ.dir (ofLPZ c.lpZ u) = PZ.dir c
      ∧ (ofLPZ c.lpZ u).question hm PZ.ty = c.question hm PZ.ty

theorem factorsX_aPres : FactorsX (aPres hm .X) := fun _ _ => ⟨rfl, rfl, rfl⟩
theorem factorsX_dPres : FactorsX (dPres hm .X) := fun _ _ => ⟨rfl, rfl, rfl⟩
theorem factorsZ_aPres : FactorsZ (aPres hm .Z) := fun _ _ => ⟨rfl, rfl, rfl⟩
theorem factorsZ_dPres : FactorsZ (dPres hm .Z) := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem param_ofLPX {PX : LinePres F m hm .X} (hfac : FactorsX PX) (c : Content F m)
    (u : Point F m) : PX.param (ofLPX c.lpX u) = PX.param c := by
  rw [LinePres.param, LinePres.param, (hfac c u).1, (hfac c u).2.1]
  rfl

theorem collProb_ofLPX {PX : LinePres F m hm .X} (hfac : FactorsX PX) (c : Content F m)
    (u : Point F m) : collProb PX d (ofLPX c.lpX u) = collProb PX d c := by
  rw [collProb, collProb, (hfac c u).2.1]

theorem param_ofLPZ {PZ : LinePres F m hm .Z} (hfac : FactorsZ PZ) (c : Content F m)
    (u : Point F m) : PZ.param (ofLPZ c.lpZ u) = PZ.param c := by
  rw [LinePres.param, LinePres.param, (hfac c u).1, (hfac c u).2.1]
  rfl

section Ops

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [PartialOrder R]
  [StarOrderedRing R] [StarProper R] {S : Question F m → POVMIn (Answer F m d) R}

theorem lineMats_ofLPX {PX : LinePres F m hm .X} (hfac : FactorsX PX) (c : Content F m)
    (u : Point F m) : PX.lineMats d S (ofLPX c.lpX u) = PX.lineMats d S c :=
  congrArg POVMIn.op
    (hatLinePOVM_congr hm S .X PX.ty PX.base PX.dir (hfac c u).2.2 (hfac c u).1 (hfac c u).2.1)

theorem lineEvalMats_ofLPX {PX : LinePres F m hm .X} (hfac : FactorsX PX) (c : Content F m)
    (u : Point F m) : PX.lineEvalMats d S (ofLPX c.lpX u) = PX.lineEvalMats d S c := by
  have hQ : hatLinePOVM (m * d) hm S .X PX.ty PX.base PX.dir (ofLPX c.lpX u)
      = hatLinePOVM (m * d) hm S .X PX.ty PX.base PX.dir c :=
    hatLinePOVM_congr hm S .X PX.ty PX.base PX.dir (hfac c u).2.2 (hfac c u).1 (hfac c u).2.1
  rw [LinePres.lineEvalMats, LinePres.lineEvalMats, hQ, param_ofLPX hfac c u]

theorem lineMats_ofLPZ {PZ : LinePres F m hm .Z} (hfac : FactorsZ PZ) (c : Content F m)
    (u : Point F m) : PZ.lineMats d S (ofLPZ c.lpZ u) = PZ.lineMats d S c :=
  congrArg POVMIn.op
    (hatLinePOVM_congr hm S .Z PZ.ty PZ.base PZ.dir (hfac c u).2.2 (hfac c u).1 (hfac c u).2.1)

theorem lineEvalMats_ofLPZ {PZ : LinePres F m hm .Z} (hfac : FactorsZ PZ) (c : Content F m)
    (u : Point F m) : PZ.lineEvalMats d S (ofLPZ c.lpZ u) = PZ.lineEvalMats d S c := by
  have hQ : hatLinePOVM (m * d) hm S .Z PZ.ty PZ.base PZ.dir (ofLPZ c.lpZ u)
      = hatLinePOVM (m * d) hm S .Z PZ.ty PZ.base PZ.dir c :=
    hatLinePOVM_congr hm S .Z PZ.ty PZ.base PZ.dir (hfac c u).2.2 (hfac c u).1 (hfac c u).2.1
  rw [LinePres.lineEvalMats, LinePres.lineEvalMats, hQ, param_ofLPZ hfac c u]

/-! ### The four bounds, read on the product

Each is the content-level bound with `avg_content_eq_pair_X` or `avg_content_eq_pair_Z` applied and
the factoring lemmas used to put the summand in the shape those identities need. -/

set_option maxHeartbeats 1000000 in
theorem avg_pair_eq_content_X {PX : LinePres F m hm .X} (hfac : FactorsX PX)
    (G : Point F m → Point F m → (F → Matrix (Anc F m) (Anc F m) R) → ℝ) :
    ∑ p : LPData F m × LPData F m, (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
        G p.1.pt p.2.pt (PX.lineEvalMats d S (pairCX p))
      = ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
        G c.uX c.uZ (PX.lineEvalMats d S c) := by
  have hmid := avg_content_eq_pair_X
    (fun D u => G D.pt u (PX.lineEvalMats d S (ofLPX D 0)))
  have hL : ∀ p : LPData F m × LPData F m,
      (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
          G p.1.pt p.2.pt (PX.lineEvalMats d S (pairCX p))
        = (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
          G p.1.pt p.2.pt (PX.lineEvalMats d S (ofLPX p.1 0)) := fun p => by
    rw [← lineEvalMats_ofLPX hfac (pairCX p) 0]
    rfl
  have hR : ∀ c : Content F m,
      (Fintype.card (Content F m) : ℝ)⁻¹ *
          G c.lpX.pt c.uZ (PX.lineEvalMats d S (ofLPX c.lpX 0))
        = (Fintype.card (Content F m) : ℝ)⁻¹ * G c.uX c.uZ (PX.lineEvalMats d S c) := fun c => by
    rw [lineEvalMats_ofLPX hfac c 0]
    rfl
  rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => hL p, ← hmid,
    Finset.sum_congr rfl fun c (_ : c ∈ univ) => hR c]

set_option maxHeartbeats 1000000 in
theorem avg_pair_eq_content_Z {PZ : LinePres F m hm .Z} (hfac : FactorsZ PZ)
    (G : Point F m → Point F m → (F → Matrix (Anc F m) (Anc F m) R) → ℝ) :
    ∑ p : LPData F m × LPData F m, (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
        G p.1.pt p.2.pt (PZ.lineEvalMats d S (pairCZ p))
      = ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
        G c.uX c.uZ (PZ.lineEvalMats d S c) := by
  have hmid := avg_content_eq_pair_Z
    (fun D u => G u D.pt (PZ.lineEvalMats d S (ofLPZ D 0)))
  have hL : ∀ p : LPData F m × LPData F m,
      (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
          G p.1.pt p.2.pt (PZ.lineEvalMats d S (pairCZ p))
        = (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
          G p.1.pt p.2.pt (PZ.lineEvalMats d S (ofLPZ p.2 0)) := fun p => by
    rw [← lineEvalMats_ofLPZ hfac (pairCZ p) 0]
    rfl
  have hR : ∀ c : Content F m,
      (Fintype.card (Content F m) : ℝ)⁻¹ *
          G c.uX c.lpZ.pt (PZ.lineEvalMats d S (ofLPZ c.lpZ 0))
        = (Fintype.card (Content F m) : ℝ)⁻¹ * G c.uX c.uZ (PZ.lineEvalMats d S c) := fun c => by
    rw [lineEvalMats_ofLPZ hfac c 0]
    rfl
  rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => hL p, ← hmid,
    Finset.sum_congr rfl fun c (_ : c ∈ univ) => hR c]

end Ops

set_option maxHeartbeats 1000000 in
/-- The fine self-consistency of the `X` line measurement involves no point at all, so the transfer
is the point-free form of the same identity. -/
theorem avg_pair_eq_content_X_self {PX : LinePres F m hm .X} (hfac : FactorsX PX)
    (G : (LinePoly F (m * d) → Matrix (Anc F m) (Anc F m) 𝒜) →
      (LinePoly F (m * d) → Matrix (Anc F m) (Anc F m) ℬ) → ℝ) :
    ∑ p : LPData F m × LPData F m, (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
        G (PX.lineMats d PA (pairCX p)) (PX.lineMats d PB (pairCX p))
      = ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
        G (PX.lineMats d PA c) (PX.lineMats d PB c) := by
  have hmid := avg_content_eq_pair_X'
    (fun D => G (PX.lineMats d PA (ofLPX D 0)) (PX.lineMats d PB (ofLPX D 0)))
  have hL : ∀ p : LPData F m × LPData F m,
      (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
          G (PX.lineMats d PA (pairCX p)) (PX.lineMats d PB (pairCX p))
        = (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
          G (PX.lineMats d PA (ofLPX p.1 0)) (PX.lineMats d PB (ofLPX p.1 0)) := fun p => by
    rw [← lineMats_ofLPX hfac (pairCX p) 0 (S := PA),
      ← lineMats_ofLPX hfac (pairCX p) 0 (S := PB)]
    rfl
  have hR : ∀ c : Content F m,
      (Fintype.card (Content F m) : ℝ)⁻¹ *
          G (PX.lineMats d PA (ofLPX c.lpX 0)) (PX.lineMats d PB (ofLPX c.lpX 0))
        = (Fintype.card (Content F m) : ℝ)⁻¹ *
          G (PX.lineMats d PA c) (PX.lineMats d PB c) := fun c => by
    rw [lineMats_ofLPX hfac c 0 (S := PA), lineMats_ofLPX hfac c 0 (S := PB)]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => hL p, ← hmid,
    Finset.sum_congr rfl fun c (_ : c ∈ univ) => hR c]

/-- The collision probability reads only the direction, so it transfers the same way. -/
theorem avg_pair_eq_content_X_collProb {PX : LinePres F m hm .X} (hfac : FactorsX PX) :
    ∑ p : LPData F m × LPData F m, (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ *
        collProb PX d (pairCX p)
      = ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * collProb PX d c := by
  have hmid := avg_content_eq_pair_X' (fun D => collProb PX d (ofLPX D 0))
  have hL : ∀ p : LPData F m × LPData F m,
      (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * collProb PX d (pairCX p)
        = (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹
          * collProb PX d (ofLPX p.1 0) := fun p => by
    rw [← collProb_ofLPX hfac (pairCX p) 0]
    rfl
  have hR : ∀ c : Content F m,
      (Fintype.card (Content F m) : ℝ)⁻¹ * collProb PX d (ofLPX c.lpX 0)
        = (Fintype.card (Content F m) : ℝ)⁻¹ * collProb PX d c := fun c => by
    rw [collProb_ofLPX hfac c 0]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => hL p, ← hmid,
    Finset.sum_congr rfl fun c (_ : c ∈ univ) => hR c]

end Factor

/-! ## `lem:qld-pairs-of-lines` on the product, from the game

The product form of the pasting conclusion, with only game-level hypotheses on the `X` and `Z` line
presentations. Every input is the content-level one of `pairs_of_lines_of_items`, read on the product
through the four transfer identities above; the combined point measurement is the dilated one
indexed by the pair of points (`combined_points_pts_dilated`), which is what makes the reading
possible. As in `pairs_of_lines_of_items`, the dilation stays inside the proof: the conclusion is an
agreement bound of the sandwich in the expanded model. -/

section Game

set_option maxHeartbeats 1600000 in
theorem pairs_of_lines_prod_of_items (hM : ‖M.ψ‖ = 1)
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
      collProb PX d c ≤ εc) :
    1 - ∑ p : LPData F m × LPData F m,
        (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * ∑ r : F × F,
          (M.reg (Anc F m)).bornProb (sand (hatMats PA .X p.1.pt) (hatMats PA .Z p.2.pt) r)
            (∑ q ∈ univ.filter fun q : LinePoly F (m * d) × LinePoly F (m * d) =>
                LinePoly.eval q.1 (PX.param (pairCX p)) = r.1
                  ∧ LinePoly.eval q.2 (PZ.param (pairCZ p)) = r.2,
              pasteLine PX PZ d PB (pairCX p) (pairCZ p) q)
      ≤ deltaPairs ε εc := by
  classical
  have hε0 : 0 ≤ ε := le_trans (by
    rw [M.one_sub_povmValue_eq]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((qldGame hm).μ_nonneg x y) (M.condFail_nonneg hM x y)) hfail
  obtain ⟨QA0, -, hQA0, -, hkA, -, -, h6, h7⟩ :=
    combined_points_pts_dilated (PA := PA) (PB := PB) hM hfail hPA hPB
  -- the two ordered-product bounds, read back at the content distribution
  have h6c : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ r : F × F,
      (extHat (F := F) (m := m) M).xSqNorm (QA0 (c.uX, c.uZ) r)
        (smulKron (hatMats PB .Z c.uZ r.2 * hatMats PB .X c.uX r.1) 1)
      ≤ 4 * deltaQ ε + 115352832 * ε :=
    le_trans (le_of_eq (avg_content_eq_pts (F := F) (m := m) fun x z =>
      ∑ r : F × F, (extHat (F := F) (m := m) M).xSqNorm (QA0 (x, z) r)
        (smulKron (hatMats PB .Z z r.2 * hatMats PB .X x r.1) 1))) h6
  have h7c : ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * ∑ r : F × F,
      (extHat (F := F) (m := m) M).xSqNorm (QA0 (c.uX, c.uZ) r)
        (smulKron (hatMats PB .X c.uX r.1 * hatMats PB .Z c.uZ r.2) 1)
      ≤ 4 * deltaQ ε + 461411328 * ε :=
    le_trans (le_of_eq (avg_content_eq_pts (F := F) (m := m) fun x z =>
      ∑ r : F × F, (extHat (F := F) (m := m) M).xSqNorm (QA0 (x, z) r)
        (smulKron (hatMats PB .X x r.1 * hatMats PB .Z z r.2) 1))) h7
  -- Bob's point measurement against his own line measurement, on each side
  have hptX := sum_content_normSq_point_line_le (PA := PA) .X PX
    (sum_content_hatMats_consistency (PB := PB) hM hfail .X) hX2
  have hptZ := sum_content_normSq_point_line_le (PA := PA) .Z PZ
    (sum_content_hatMats_consistency (PB := PB) hM hfail .Z) hZ2
  -- the two marginal consistencies, at the content distribution
  have hmargXc := sum_content_marg_line_le (PB := PB) .X PX
    (QA := fun c : Content F m => QA0 (c.uX, c.uZ)) (fun c => hQA0 _) hPB
    (κ := kappaPairs ε) (η := 2 * (172 * ε) + 2 * (172 * ε))
    (le_trans h6c (by rw [kappaPairs]; nlinarith)) hptX
  have hmargZc := sum_content_marg_line_le (PB := PB) .Z PZ
    (QA := fun c : Content F m => QA0 (c.uX, c.uZ)) (fun c => hQA0 _) hPB
    (κ := kappaPairs ε) (η := 2 * (172 * ε) + 2 * (172 * ε))
    (le_trans h7c (le_of_eq (show 4 * deltaQ ε + 461411328 * ε = kappaPairs ε from by
      rw [kappaPairs]))) hptZ
  -- ... read on the product
  have hmargX : ∑ p : LPData F m × LPData F m,
      (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * ∑ a : F,
        (extHat (F := F) (m := m) M).xSqNorm (∑ q : F, QA0 (p.1.pt, p.2.pt) (a, q))
          (smulKron (PX.lineEvalMats d PB (pairCX p) a) 1)
      ≤ 2 * (10 * kappaPairs ε) + 2 * (2 * (172 * ε) + 2 * (172 * ε)) :=
    le_trans (le_of_eq (avg_pair_eq_content_X hfacX fun x z A =>
      ∑ a : F, (extHat (F := F) (m := m) M).xSqNorm (∑ q : F, QA0 (x, z) (a, q))
        (smulKron (A a) 1))) hmargXc
  have hmargZ : ∑ p : LPData F m × LPData F m,
      (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * ∑ b : F,
        (extHat (F := F) (m := m) M).xSqNorm (∑ q : F, QA0 (p.1.pt, p.2.pt) (q, b))
          (smulKron (PZ.lineEvalMats d PB (pairCZ p) b) 1)
      ≤ 2 * (10 * kappaPairs ε) + 2 * (2 * (172 * ε) + 2 * (172 * ε)) :=
    le_trans (le_of_eq (avg_pair_eq_content_Z hfacZ fun x z A =>
      ∑ b : F, (extHat (F := F) (m := m) M).xSqNorm (∑ q : F, QA0 (x, z) (q, b))
        (smulKron (A b) 1))) hmargZc
  -- the fine self-consistency, read on the product
  have hself : ∑ p : LPData F m × LPData F m,
      (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * ∑ f : LinePoly F (m * d),
        (M.reg (Anc F m)).xSqNorm (PX.lineMats d PA (pairCX p) f)
          (PX.lineMats d PB (pairCX p) f) ≤ 172 * ε :=
    le_trans (le_of_eq (avg_pair_eq_content_X_self hfacX fun A B =>
      ∑ f : LinePoly F (m * d), (M.reg (Anc F m)).xSqNorm (A f) (B f))) hX1
  have hcollp : ∑ p : LPData F m × LPData F m,
      (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * collProb PX d (pairCX p) ≤ εc :=
    le_trans (le_of_eq (avg_pair_eq_content_X_collProb hfacX)) hcoll
  -- the pasting lemma on the product, read back on the expanded model
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => 1 - t) ?_))
    (le_trans (pairs_of_lines_prod PX PZ (fun p => hQA0 _) hM hPA hPB hmargX hmargZ hself hcollp)
      (le_of_eq (by rw [deltaPairs, deltaPairsD])))
  refine Finset.sum_congr rfl fun p _ => congrArg (fun t : ℝ =>
    (Fintype.card (LPData F m × LPData F m) : ℝ)⁻¹ * t) (Finset.sum_congr rfl fun r _ => ?_)
  rw [BipartiteModel.jointModel_bornProb, smulKron_apply, Matrix.one_apply_eq, one_smul,
    hkA (p.1.pt, p.2.pt) r]

end Game

end MIPRE.QLD

end
end

/- MIPRE.Background.QLD.Pulling -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The estimates of `lem:qld-pauli-selfcons`, by polynomial outcome

`MIPRE/Background/QLD/AncTransport.lean` closes the identities of the paper's pulling chain. Its
estimates --- displays `eq:qld-pulling-7` and `eq:qld-pulling-11` --- consume the second item of
`lem:qld-helper`, but not in the form that lemma is stated in. The helper is stated at an outcome
`a` in `F_q`, which is what the expansion stage produces; the chain sums over the *polynomial*
outcomes `g` of the simultaneous measurement, because the label `coded(g) . u-tilde` it carries is
a function of `g` and not of `g(u)`.

The two sums are equal, not merely comparable. Within a fibre of the evaluation the pair
measurement's outcomes are orthogonal projectors, so every cross term of the squared norm
vanishes, and the fibres partition the outcomes. That is `StateModel.snorm_sq_sum_orthogonal` of
`MIPRE/Foundations/ModelCalculus.lean`, and the helper in the chain's own indexing is its
corollary.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The estimates about a single
vector `v` and matrices on its index set are stated in a state model `M : StateModel 𝒞`
(`snorm v T` is `M.snorm T`, `qform v T` is `M.qform T`, the adjoint is `star`), and the positivity
of a sandwich is that of the represented operator. The estimates about two parties are stated in a
bipartite model: `aOp A * bOp B` is `M.πA A * M.πB B`, and the agreement operator is an element of
the model's algebra. In `fact:add-a-proj` the register factor is a matrix of scalars on a register
of the second player, `B ⊗ T` being `smulKron B T` in the matrices over the second player's
algebra, ordered as they are (`MatrixStar`). The helper in the chain's indexing is stated for any
`SimulPair M S K ι δ`. The matrix `snorm_sq_sum_orthogonal` of this file is
`StateModel.snorm_sq_sum_orthogonal`, and is used from `ModelCalculus.lean`.
-/

noncomputable section

namespace MIPRE

open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## The agreement operator, and inserting it as a near-identity

Display `eq:qld-pulling-1` right-multiplies by
`sum_g (S-hat^W_g)_{A A'} (x) (M-hat^{(Point,W),u}_{g(u)})_{B A''}`, which the first item of
`lem:qld-helper` says is close to the identity on the state. What makes the step cheap is that this
operator is a *projection*: the outcomes of the pair measurement are orthogonal, so the cross terms
vanish, and the opposite party's factors are projectors. Its deficit from the identity is then
exactly one minus the agreement, with no Cauchy--Schwarz anywhere. -/

section Agree

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] {G : Type*} [Fintype G]

/-- **The agreement operator** `sum_g S_g (x) B_g` of a family on one party against a family on the
other, indexed by the same outcome. -/
def agreeOp (M : BipartiteModel 𝒞 𝒜 ℬ) (S : G → 𝒜) (B : G → ℬ) : 𝒞 :=
  ∑ g, M.πA (S g) * M.πB (B g)

theorem agreeOp_conjTranspose (M : BipartiteModel 𝒞 𝒜 ℬ) {S : G → 𝒜} {B : G → ℬ}
    (hS : ∀ g, star (S g) = S g) (hB : ∀ g, star (B g) = B g) :
    star (agreeOp M S B) = agreeOp M S B := by
  rw [agreeOp, star_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [M.star_πA_mul_πB, hS, hB]

/-- **It is idempotent**, because the first party's outcomes are orthogonal and the second party's
factors are projectors. -/
theorem agreeOp_mul_self [DecidableEq G] (M : BipartiteModel 𝒞 𝒜 ℬ) {S : G → 𝒜}
    (hS : IsPVMIn S) {B : G → ℬ} (hB : ∀ g, B g * B g = B g) :
    agreeOp M S B * agreeOp M S B = agreeOp M S B := by
  rw [agreeOp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single g (fun g' _ hg' => by
      rw [M.πA_mul_πB_mul, hS.orthogonal (Ne.symm hg'), map_zero, zero_mul])
    fun hmem => absurd (Finset.mem_univ g) hmem,
    M.πA_mul_πB_mul, hS.idem, hB]

theorem qform_agreeOp (M : BipartiteModel 𝒞 𝒜 ℬ) (S : G → 𝒜) (B : G → ℬ) :
    M.qform (agreeOp M S B) = ∑ g, M.bornProb (S g) (B g) := by
  rw [agreeOp, M.qform_sum]
  rfl

/-- **The deficit of the agreement operator from the identity is one minus the agreement.** No
Cauchy--Schwarz: the operator is a projection, so its squared deviation is linear in it. -/
theorem snorm_sq_one_sub_agreeOp [DecidableEq G] {M : BipartiteModel 𝒞 𝒜 ℬ} (hM : ‖M.ψ‖ = 1)
    {S : G → 𝒜} (hS : IsPVMIn S) {B : G → ℬ} (hBsa : ∀ g, star (B g) = B g)
    (hB : ∀ g, B g * B g = B g) :
    M.snorm (1 - agreeOp M S B) ^ 2 = 1 - ∑ g, M.bornProb (S g) (B g) := by
  have hsa := agreeOp_conjTranspose M hS.star_eq hBsa
  have hid := agreeOp_mul_self M hS hB
  have hkey : star ((1 : 𝒞) - agreeOp M S B) * (1 - agreeOp M S B) = 1 - agreeOp M S B := by
    rw [star_sub, star_one, hsa]
    calc (1 - agreeOp M S B) * (1 - agreeOp M S B)
        = 1 - agreeOp M S B - agreeOp M S B + agreeOp M S B * agreeOp M S B := by noncomm_ring
      _ = 1 - agreeOp M S B := by rw [hid]; abel
  rw [M.snorm_sq_eq_qform, hkey, M.qform_sub, M.qform_one hM, qform_agreeOp]

/-- **Inserting the near-identity costs at most its own deficit.** A contraction on the left cannot
amplify it, which is the whole of display `eq:qld-pulling-1`. -/
theorem snorm_sub_mul_agreeOp_le (M : BipartiteModel 𝒞 𝒜 ℬ) {X : 𝒞} (hX : M.Bnd X 1)
    (S : G → 𝒜) (B : G → ℬ) :
    M.snorm (X - X * agreeOp M S B) ≤ M.snorm (1 - agreeOp M S B) := by
  rw [show X - X * agreeOp M S B = X * (1 - agreeOp M S B) by rw [mul_sub, mul_one]]
  exact le_trans (M.snorm_mul_le hX _) (le_of_eq (one_mul _))

end Agree

/-! ## The paper's `fact:add-a-proj`, in the shape the chain uses it -/

section AddAProj

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [PartialOrder R]
  [StarOrderedRing R] [StarProper R] {anc X : Type*} [Fintype anc] [DecidableEq anc]
  [Fintype X]

/-- **A family of projections tensored with a projective measurement of a register sums to at most
the identity.** The complement is `∑_x (1 - B_x) ⊗ T_x`, a sum of nonnegative terms. This is what
displays `eq:qld-pulling-8` and `eq:qld-pulling-10` use to discard the index the sandwich runs
over. -/
theorem sum_kron_le_one {B : X → R} (hBsa : ∀ x, star (B x) = B x)
    (hB : ∀ x, B x * B x = B x) {T : X → Matrix anc anc ℂ} (hT : IsPVM T) :
    (∑ x, smulKron (B x) (T x)) ≤ (1 : Matrix anc anc R) := by
  have hrw : (1 : Matrix anc anc R) - ∑ x, smulKron (B x) (T x)
      = ∑ x, smulKron (1 - B x) (T x) := by
    rw [Finset.sum_congr rfl fun x (_ : x ∈ univ) => (smulKron_sub_left 1 (B x) (T x)).symm,
      Finset.sum_sub_distrib, ← smulKron_sum_right, hT.sum_eq_one, smulKron_one_one]
  refine sub_nonneg.mp ?_
  rw [hrw]
  refine Finset.sum_nonneg fun x _ => smulKron_nonneg_of_proj ?_ ?_
  · refine posSemidef_of_proj ?_ ?_
    · rw [star_sub, star_one, hBsa]
    · calc (1 - B x) * (1 - B x) = 1 - B x - B x + B x * B x := by noncomm_ring
        _ = 1 - B x := by rw [hB]; abel
  · rw [hT.isSelfAdjoint, hT.idem]

/-- **Discarding that index.** Against a nonnegative operator on the other party, the family's
total contribution is at most the operator's own weight. The second player's algebra is the
matrices over `R` on the register. -/
theorem sum_bornProb_kron_le {𝒞 𝒜 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜]
    [StarRing 𝒜] [Algebra ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (M : BipartiteModel 𝒞 𝒜 (Matrix anc anc R)) {A : 𝒜} (hA : 0 ≤ A) {B : X → R}
    (hBsa : ∀ x, star (B x) = B x) (hB : ∀ x, B x * B x = B x) {T : X → Matrix anc anc ℂ}
    (hT : IsPVM T) :
    ∑ x, M.bornProb A (smulKron (B x) (T x)) ≤ M.bornProb A 1 := by
  rw [← M.bornProb_sum_right]
  exact bornProb_mono_right M hA (sum_kron_le_one hBsa hB hT)

end AddAProj

/-! ## The middle of `eq:qld-pulling-10`'s justification

Between `fact:add-a-proj` at the top and the helper at the bottom, the estimate does two things.
It expands a squared norm over the orthogonal outcomes of a projective family into a sum of
sandwiches, one per outcome, and it then *moves* the measurement being sandwiched from one party
to the other. The move is the only place in the chain where Cauchy--Schwarz is used, and it is
where the `O(sqrt(eps))` of display `eq:qld-pulling-13` comes from: the two placements of the
point measurement differ by `eps` in summed squared state distance, and substituting one for the
other costs twice its square root.

Nothing here knows about the chain's indices. The projective family, the operators beside it and
the two placements are arbitrary; what is used of the geometry is that the measurement being
moved is a projection commuting with what it sandwiches, which in the chain holds because the two
act on different parties. -/

section Substitute

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] {ι : Type*}

/-- **A projection is represented by a positive operator.** -/
theorem π_nonneg_of_isStarProjection (M : StateModel 𝒞) {P : 𝒞} (hP : IsStarProjection P) :
    0 ≤ M.π P := by
  have h : P = star P * P := by rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  rw [h]
  exact M.π_star_mul_self_nonneg P

/-- **A projector's sandwich is the squared norm of half of it.** The `sqrt(1)` factors of the
chain's Cauchy--Schwarz are read off a sandwich this way. -/
theorem snorm_sq_proj_mul_eq_qform (M : StateModel 𝒞) {S Y : 𝒞} (hSsa : star S = S)
    (hSidem : S * S = S) (hYsa : star Y = Y) :
    M.snorm (S * Y) ^ 2 = M.qform (Y * S * Y) := by
  rw [M.snorm_sq_eq_qform, star_mul, hSsa, hYsa]
  congr 1
  rw [mul_assoc, ← mul_assoc S S Y, hSidem, ← mul_assoc]

/-- **A sandwiched positive operator is a nonnegative form.** -/
theorem qform_sandwich_nonneg (M : StateModel 𝒞) {P : 𝒞} (hP : 0 ≤ M.π P) (W : 𝒞) :
    0 ≤ M.qform (star W * P * W) := by
  refine M.qform_nonneg ?_
  rw [map_mul, map_mul, map_star]
  exact star_left_conjugate_nonneg hP _

/-- **The squared norm of a sum over orthogonal outcomes is a sum of sandwiches.** One term per
outcome, with the operator beside it on both sides; the cross terms vanish because the outcomes
annihilate each other. -/
theorem snorm_sq_sum_proj_sandwich [Fintype ι] [DecidableEq ι] (M : StateModel 𝒞)
    {P : ι → 𝒞} (hP : IsPVMIn P) (W : ι → 𝒞) (s : Finset ι) :
    M.snorm (∑ i ∈ s, P i * W i) ^ 2 = ∑ i ∈ s, M.qform (star (W i) * P i * W i) := by
  rw [M.snorm_sq_sum_proj_mul hP.star_eq (fun i j hij => hP.orthogonal hij) W s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star (W i) * star (P i) * (P i * W i) = star (W i) * P i * W i := by
    rw [hP.star_eq, mul_assoc, ← mul_assoc (P i) (P i) (W i), hP.idem, ← mul_assoc]
  rw [M.snorm_sq_eq_qform, star_mul, h]

/-- **Dropping a constraint on the outcomes.** Every sandwich is nonnegative, so enlarging the set
summed over only increases the total. -/
theorem sum_qform_sandwich_le_of_subset [Fintype ι] (M : StateModel 𝒞) {P : ι → 𝒞}
    (hP : IsPVMIn P) (W : ι → 𝒞) {s t : Finset ι} (hst : s ⊆ t) :
    ∑ i ∈ s, M.qform (star (W i) * P i * W i) ≤ ∑ i ∈ t, M.qform (star (W i) * P i * W i) :=
  Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ =>
    qform_sandwich_nonneg M (π_nonneg_of_isStarProjection M (hP.isStarProjection i)) (W i)

/-- **Cauchy--Schwarz across an index, with the first family not self-adjoint.**
With `A` self-adjoint, `A * R` is already `star A * R`; the projector form of the chain's swap
needs the general one. -/
theorem abs_sum_qform_conjTranspose_mul_le (M : StateModel 𝒞) (s : Finset ι)
    (A R : ι → 𝒞) :
    |∑ i ∈ s, M.qform (star (A i) * R i)|
      ≤ Real.sqrt (∑ i ∈ s, M.snorm (A i) ^ 2) * Real.sqrt (∑ i ∈ s, M.snorm (R i) ^ 2) := by
  have hpt : ∀ i ∈ s, |M.qform (star (A i) * R i)| ≤ M.snorm (A i) * M.snorm (R i) :=
    fun i _ => M.abs_qform_star_mul_le (A i) (R i)
  refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt)) ?_
  have hsq := sum_mul_sq_le_sq_mul_sq s (fun i => M.snorm (A i)) (fun i => M.snorm (R i))
  have hn : (0 : ℝ) ≤ ∑ i ∈ s, M.snorm (A i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ i ∈ s, M.snorm (A i) * M.snorm (R i))
      ≤ |∑ i ∈ s, M.snorm (A i) * M.snorm (R i)| := le_abs_self _
    _ = Real.sqrt ((∑ i ∈ s, M.snorm (A i) * M.snorm (R i)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i ∈ s, M.snorm (A i) ^ 2) * ∑ i ∈ s, M.snorm (R i) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_mul hn _

/-- **Display `eq:qld-pulling-13`, with the deviation read through the projector.** The chain's
second remaining estimate sandwiches a *projector* with the measurement it swaps, and what bounds
the cost is the deviation read through that projector --- summing the projector away is what makes
the bound `eps` rather than `eps` times the number of pair outcomes, which is what the bare form
below would give. Otherwise the two are the same argument. -/
theorem abs_sum_qform_swap_proj_le (M : StateModel 𝒞) (s : Finset ι) {X Y S : ι → 𝒞}
    {ε : ℝ} (hXsa : ∀ i, star (X i) = X i) (hXidem : ∀ i, X i * X i = X i)
    (hYsa : ∀ i, star (Y i) = Y i) (hSsa : ∀ i, star (S i) = S i)
    (hSidem : ∀ i, S i * S i = S i) (hcomm : ∀ i, X i * S i = S i * X i)
    (hε : ∑ i ∈ s, M.snorm (S i * (X i - Y i)) ^ 2 ≤ ε)
    (hY : ∑ i ∈ s, M.snorm (S i * Y i) ^ 2 ≤ 1)
    (hX : ∑ i ∈ s, M.snorm (S i * X i) ^ 2 ≤ 1) :
    |(∑ i ∈ s, M.qform (X i * S i)) - ∑ i ∈ s, M.qform (Y i * S i * Y i)|
      ≤ 2 * Real.sqrt ε := by
  have hdev : ∀ i, star (X i - Y i) = X i - Y i := fun i => by
    rw [star_sub, hXsa, hYsa]
  have hterm : ∀ i ∈ s, M.qform (X i * S i) - M.qform (Y i * S i * Y i)
      = M.qform ((X i - Y i) * (S i * Y i)) + M.qform ((X i - Y i) * (S i * X i)) := by
    intro i _
    have hXSX : X i * S i * X i = X i * S i := by
      rw [mul_assoc, ← hcomm i, ← mul_assoc, hXidem]
    have hflip : M.qform (Y i * S i * (X i - Y i))
        = M.qform ((X i - Y i) * (S i * Y i)) := by
      rw [← M.qform_star (Y i * S i * (X i - Y i))]
      congr 1
      rw [star_mul, star_mul, hdev, hSsa, hYsa]
    rw [← hXSX, ← M.qform_sub, ← hflip, ← M.qform_add]
    congr 1
    noncomm_ring
  have hsplit : (∑ i ∈ s, M.qform (X i * S i)) - ∑ i ∈ s, M.qform (Y i * S i * Y i)
      = (∑ i ∈ s, M.qform ((X i - Y i) * (S i * Y i)))
        + ∑ i ∈ s, M.qform ((X i - Y i) * (S i * X i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have hb : ∀ Z : ι → 𝒞, (∑ i ∈ s, M.snorm (S i * Z i) ^ 2) ≤ 1 →
      |∑ i ∈ s, M.qform ((X i - Y i) * (S i * Z i))| ≤ Real.sqrt ε := by
    intro Z hZ
    have hcong : ∀ i ∈ s, M.qform ((X i - Y i) * (S i * Z i))
        = M.qform (star (S i * (X i - Y i)) * (S i * Z i)) := by
      intro i _
      congr 1
      rw [star_mul, hSsa, hdev i, mul_assoc, ← mul_assoc (S i) (S i), hSidem]
    rw [Finset.sum_congr rfl hcong]
    refine le_trans (abs_sum_qform_conjTranspose_mul_le M s
      (fun i => S i * (X i - Y i)) (fun i => S i * Z i)) ?_
    have h1 : Real.sqrt (∑ i ∈ s, M.snorm (S i * Z i) ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hZ
    calc Real.sqrt (∑ i ∈ s, M.snorm (S i * (X i - Y i)) ^ 2)
          * Real.sqrt (∑ i ∈ s, M.snorm (S i * Z i) ^ 2)
        ≤ Real.sqrt (∑ i ∈ s, M.snorm (S i * (X i - Y i)) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt ε := by rw [mul_one]; exact Real.sqrt_le_sqrt hε
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  have := hb Y hY
  have := hb X hX
  linarith

/-- **Display `eq:qld-pulling-13`: moving the sandwiched measurement across costs
`2 sqrt(eps)`.** `X` and `Y` are the two placements of one projective measurement, `X` the one
that commutes with the projector `S` it sandwiches; `eps` bounds the summed squared state
distance between them. Writing the difference of the two sandwiches as a sum of two terms, each
with the deviation `X - Y` on one side, and applying Cauchy--Schwarz across the index to each,
leaves `sqrt(eps)` twice --- the other factor of each product being a mass at most one.

The sandwich on the `X` side has collapsed: `X S X = X S` there, since `X` is a projection
commuting with `S`. That is why only the `Y` side is written with both halves. -/
theorem abs_sum_qform_swap_le (M : StateModel 𝒞) (s : Finset ι) {X Y S : ι → 𝒞} {ε : ℝ}
    (hXsa : ∀ i, star (X i) = X i) (hXidem : ∀ i, X i * X i = X i)
    (hYsa : ∀ i, star (Y i) = Y i) (hSsa : ∀ i, star (S i) = S i)
    (hcomm : ∀ i, X i * S i = S i * X i)
    (hε : ∑ i ∈ s, M.snorm (X i - Y i) ^ 2 ≤ ε)
    (hY : ∑ i ∈ s, M.snorm (S i * Y i) ^ 2 ≤ 1)
    (hX : ∑ i ∈ s, M.snorm (S i * X i) ^ 2 ≤ 1) :
    |(∑ i ∈ s, M.qform (X i * S i)) - ∑ i ∈ s, M.qform (Y i * S i * Y i)|
      ≤ 2 * Real.sqrt ε := by
  have hdev : ∀ i, star (X i - Y i) = X i - Y i := fun i => by
    rw [star_sub, hXsa, hYsa]
  have hterm : ∀ i ∈ s, M.qform (X i * S i) - M.qform (Y i * S i * Y i)
      = M.qform ((X i - Y i) * (S i * Y i)) + M.qform ((X i - Y i) * (S i * X i)) := by
    intro i _
    have hXSX : X i * S i * X i = X i * S i := by
      rw [mul_assoc, ← hcomm i, ← mul_assoc, hXidem]
    have hflip : M.qform (Y i * S i * (X i - Y i))
        = M.qform ((X i - Y i) * (S i * Y i)) := by
      rw [← M.qform_star (Y i * S i * (X i - Y i))]
      congr 1
      rw [star_mul, star_mul, hdev, hSsa, hYsa]
    rw [← hXSX, ← M.qform_sub, ← hflip, ← M.qform_add]
    congr 1
    noncomm_ring
  have hsplit : (∑ i ∈ s, M.qform (X i * S i)) - ∑ i ∈ s, M.qform (Y i * S i * Y i)
      = (∑ i ∈ s, M.qform ((X i - Y i) * (S i * Y i)))
        + ∑ i ∈ s, M.qform ((X i - Y i) * (S i * X i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have hdevε : Real.sqrt (∑ i ∈ s, M.snorm (X i - Y i) ^ 2) ≤ Real.sqrt ε :=
    Real.sqrt_le_sqrt hε
  have hb : ∀ Z : ι → 𝒞, (∑ i ∈ s, M.snorm (S i * Z i) ^ 2) ≤ 1 →
      |∑ i ∈ s, M.qform ((X i - Y i) * (S i * Z i))| ≤ Real.sqrt ε := by
    intro Z hZ
    have hcs := abs_sum_qform_conjTranspose_mul_le M s (fun i => X i - Y i)
      (fun i => S i * Z i)
    simp only [hdev] at hcs
    refine le_trans hcs ?_
    have h1 : Real.sqrt (∑ i ∈ s, M.snorm (S i * Z i) ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hZ
    calc Real.sqrt (∑ i ∈ s, M.snorm (X i - Y i) ^ 2)
          * Real.sqrt (∑ i ∈ s, M.snorm (S i * Z i) ^ 2)
        ≤ Real.sqrt (∑ i ∈ s, M.snorm (X i - Y i) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt ε := by rw [mul_one]; exact hdevε
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  have := hb Y hY
  have := hb X hX
  linarith

end Substitute

/-! ## Display `eq:qld-pulling-3`: inserting the other party's outcome

The expansion stage leaves one party's projector beside the *other* party's point measurement.
The chain then inserts a copy of that measurement on the first party's side, which is where the
self-consistency of `lem:qld-win` is spent. Two things make the step cost exactly that and no
more. The deficit of the insertion is the cross-party deviation itself, because the outcome being
inserted beside is a projection and the two parties commute; and the projective family in front
is indexed through a map to the measurement's own outcomes, so the fibres of that map --- and not
the whole index --- are what the sum sees. -/

section Insert

section Fibre

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **A projective family in front, indexed through a map to the operators' own index.** Each
fibre of the map contributes at most the operator it names, because the projectors in a fibre sum
to a projection and a projection is a contraction. Without the fibres this would be false: the
index `i` can be far larger than `k`, and summing one operator once per `i` would multiply the
bound by the size of a fibre. -/
theorem sum_snorm_sq_proj_comp_le (M : StateModel 𝒞) {P : ι → 𝒞} (hP : IsPVMIn P)
    (c : ι → κ) (Z : κ → 𝒞) :
    ∑ i, M.snorm (P i * Z (c i)) ^ 2 ≤ ∑ k, M.snorm (Z k) ^ 2 := by
  have hsplit : ∑ i, M.snorm (P i * Z (c i)) ^ 2
      = ∑ k, ∑ i ∈ univ.filter fun i => c i = k, M.snorm (P i * Z (c i)) ^ 2 :=
    (Finset.sum_fiberwise (univ : Finset ι) c fun i => M.snorm (P i * Z (c i)) ^ 2).symm
  rw [hsplit]
  refine Finset.sum_le_sum fun k _ => ?_
  have hfib : ∑ i ∈ univ.filter fun i => c i = k, M.snorm (P i * Z (c i)) ^ 2
      = ∑ i ∈ univ.filter fun i => c i = k, M.snorm (P i * Z k) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hfib, ← M.snorm_sq_sum_orthogonal hP (Z k) (univ.filter fun i => c i = k)]
  have h := M.snorm_mul_le (M.bnd_one_of_isStarProjection ((hP.coarse c).isStarProjection k))
    (Z k)
  rw [one_mul] at h
  exact pow_le_pow_left₀ (M.snorm_nonneg _) h 2

end Fibre

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The deficit of the insertion is the cross-party deviation.** Inserting one party's outcome
in front of the other party's costs `(1 - A) B`, which is `B (B - A)` because `B` is a projection
and the two parties commute --- and a projection in front costs nothing. -/
theorem snorm_one_sub_aOp_mul_bOp_le (M : BipartiteModel 𝒞 𝒜 ℬ) (A : 𝒜) {B : ℬ}
    (hBsa : star B = B) (hBidem : B * B = B) :
    M.snorm ((1 - M.πA A) * M.πB B) ≤ M.snorm (M.πA A - M.πB B) := by
  have hrw : (1 - M.πA A) * M.πB B = M.πB B * (M.πB B - M.πA A) := by
    rw [sub_mul, mul_sub, one_mul, ← map_mul M.πB B B, hBidem, (M.commute A B).eq]
  have hbnd : M.Bnd (M.πB B) 1 := M.bnd_πB_of_isStarProjection ⟨hBidem, hBsa⟩
  rw [hrw, M.snorm_sub_comm (M.πA A) (M.πB B)]
  simpa using M.snorm_mul_le hbnd (M.πB B - M.πA A)

/-- **Display `eq:qld-pulling-3`.** Inserting the other party's outcome beside each term of a
projective family, the family being indexed through the measurement's own outcomes, costs the
measurement's summed cross-consistency and nothing else. -/
theorem sum_snorm_sq_insert_le (M : BipartiteModel 𝒞 𝒜 ℬ) {P : ι → 𝒞} (hP : IsPVMIn P)
    (c : ι → κ) (A : κ → 𝒜) {B : κ → ℬ} (hBsa : ∀ k, star (B k) = B k)
    (hBidem : ∀ k, B k * B k = B k) {ε : ℝ} (hcons : ∑ k, M.xSqNorm (A k) (B k) ≤ ε) :
    ∑ i, M.snorm (P i * ((1 - M.πA (A (c i))) * M.πB (B (c i)))) ^ 2 ≤ ε := by
  refine le_trans (sum_snorm_sq_proj_comp_le M.toStateModel hP c
    fun k => (1 - M.πA (A k)) * M.πB (B k)) ?_
  refine le_trans (Finset.sum_le_sum fun k (_ : k ∈ univ) => ?_) hcons
  rw [M.xSqNorm_eq_sq]
  exact pow_le_pow_left₀ (M.snorm_nonneg _)
    (snorm_one_sub_aOp_mul_bOp_le M (A k) (hBsa k) (hBidem k)) 2

end Insert

/-! ## The final passage: coarse-graining the self-consistency

What the chain establishes is that the whole family of exact Pauli outcomes agrees across the
parties. What `lem:qld-swap` consumes is one binary observable, read off that family by a
function of the outcome. The passage between the two is the paper's `fact:agreement`,
`fact:data-processing` and `fact:agreement` again, and for *projective* families it is free: the
summed deviation and the agreement probability determine each other exactly, and agreement can
only increase under a relabelling. Foundations has that as `BipartiteModel.sum_xSqNorm_map_le`, on
POVMs; a projective family is one (`IsPVMIn.toPOVMIn`). -/

section Coarse

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]
  {Λ Λ' : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype Λ'] [DecidableEq Λ']

/-- **Coarse-graining a cross-party consistency costs nothing.** Two projective measurements
relabelled the same way stay as close as they were --- with no factor for the size of a fibre,
which a per-fibre triangle inequality would have cost. -/
theorem sum_xSqNorm_fibre_le {M : BipartiteModel 𝒞 𝒜 ℬ} (hM : ‖M.ψ‖ = 1) {A : Λ → 𝒜}
    {B : Λ → ℬ} (hA : IsPVMIn A) (hB : IsPVMIn B) (f : Λ → Λ') :
    ∑ c, M.xSqNorm (∑ a ∈ univ.filter fun a => f a = c, A a)
        (∑ a ∈ univ.filter fun a => f a = c, B a)
      ≤ ∑ a, M.xSqNorm (A a) (B a) := by
  have h := M.sum_xSqNorm_map_le hM hA.toPOVMIn hB.toPOVMIn hA hB f
  simpa only [POVMIn.map_op, IsPVMIn.toPOVMIn_op] using h

end Coarse

end MIPRE

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

section Helper

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']

namespace SimulPair

variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ}

variable (P : SimulPair M S K ι δ)

/-- **The evaluated marginal's same-party product, split by polynomial outcome.** The evaluated
marginal at `a` is the sum of the polynomial-indexed outcomes over the fibre `g(u) = a`, and those
are orthogonal projections, so the squared norms add. -/
theorem snorm_sq_evalMarg_eq_sum_polyMarg (W : Bas) (u : Point F m) (a : F) :
    K.snorm (K.πA ((evalMarg P.SA W u).op a * (1 - ι.ΦA (hatMats S.PA W u a)))) ^ 2
      = ∑ g ∈ univ.filter fun g : LowIndDegPoly (F := F) (m := m) (d := d) => g.eval u = a,
          K.snorm (K.πA ((polyMarg P.SA W).op g * (1 - ι.ΦA (hatMats S.PA W u a)))) ^ 2 := by
  have hsplit : (evalMarg P.SA W u).op a
      = ∑ g ∈ univ.filter fun g : LowIndDegPoly (F := F) (m := m) (d := d) => g.eval u = a,
          (polyMarg P.SA W).op g := by
    rw [evalMarg_eq_map_polyMarg]
    exact POVMIn.map_op _ _ _
  rw [hsplit, map_mul, map_sum,
    K.snorm_sq_sum_orthogonal ((isPVM_polyMarg P.SA_proj W).map K.πA)]
  exact Finset.sum_congr rfl fun g _ => by rw [map_mul]

/-- **Item 2 of `lem:qld-helper`, in the chain's own indexing**: the same-party product of the
*polynomial-indexed* marginal with the complement of Alice's point measurement at that outcome's
own value. This is the form displays `eq:qld-pulling-7` and `eq:qld-pulling-11` consume. -/
theorem sum_snorm_sq_polyMarg_one_sub_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (W : Bas) :
    ∑ u, uniform (Point F m) u
        * ∑ g : LowIndDegPoly (F := F) (m := m) (d := d),
          K.snorm (K.πA ((polyMarg P.SA W).op g
            * (1 - ι.ΦA (hatMats S.PA W u (g.eval u))))) ^ 2
      ≤ 4 * δ + 2 * (172 * ε) := by
  have h := P.sum_snorm_sq_evalMarg_one_sub_le hfail W
  have hu : ∀ u : Point F m,
      (∑ a : F, K.snorm (K.πA ((evalMarg P.SA W u).op a
          * (1 - ι.ΦA (hatMats S.PA W u a)))) ^ 2)
        = ∑ g : LowIndDegPoly (F := F) (m := m) (d := d),
          K.snorm (K.πA ((polyMarg P.SA W).op g
            * (1 - ι.ΦA (hatMats S.PA W u (g.eval u))))) ^ 2 :=
    fun u => by
      rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) =>
        P.snorm_sq_evalMarg_eq_sum_polyMarg W u a]
      rw [← Finset.sum_fiberwise (univ : Finset (LowIndDegPoly (F := F) (m := m) (d := d)))
        (fun g => g.eval u) fun g => K.snorm (K.πA ((polyMarg P.SA W).op g
          * (1 - ι.ΦA (hatMats S.PA W u (g.eval u))))) ^ 2]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g hg => by
        rw [(Finset.mem_filter.mp hg).2]
  rwa [Finset.sum_congr rfl fun u (_ : u ∈ univ) => by rw [hu u]] at h

/-- **Display `eq:qld-pulling-14`**: the complement of the helper's agreement, read by polynomial
outcome. The sub-chain that justifies `eq:qld-pulling-10` terminates here, and the bound is the
helper's own `delta_S`: the marginal's outcomes sum to the identity, so the complementary mass is
one minus the agreement. -/
theorem sum_bornProb_polyMarg_one_sub_le (W : Bas) :
    ∑ u, uniform (Point F m) u * ∑ g : LowIndDegPoly (F := F) (m := m) (d := d),
        K.bornProb ((polyMarg P.SA W).op g) (1 - ι.ΦB (hatMats S.PB W u (g.eval u)))
      ≤ δ := by
  have hlow := P.sum_bornProb_polyMarg_ge W
  have hsplit : ∀ u : Point F m,
      (∑ g : LowIndDegPoly (F := F) (m := m) (d := d),
          K.bornProb ((polyMarg P.SA W).op g) (1 - ι.ΦB (hatMats S.PB W u (g.eval u))))
        = 1 - ∑ g : LowIndDegPoly (F := F) (m := m) (d := d),
            K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB (hatMats S.PB W u (g.eval u))) := by
    intro u
    rw [Finset.sum_congr rfl fun g (_ : g ∈ univ) =>
        K.bornProb_sub_right ((polyMarg P.SA W).op g) 1 (ι.ΦB (hatMats S.PB W u (g.eval u))),
      Finset.sum_sub_distrib, ← K.bornProb_sum_left, (polyMarg P.SA W).sum_op,
      K.bornProb_one_one P.ψ_unit]
  rw [Finset.sum_congr rfl fun u (_ : u ∈ univ) => by rw [hsplit u],
    Finset.sum_congr rfl fun u (_ : u ∈ univ) =>
      show uniform (Point F m) u * (1 - ∑ g : LowIndDegPoly (F := F) (m := m) (d := d),
            K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB (hatMats S.PB W u (g.eval u))))
          = uniform (Point F m) u - uniform (Point F m) u
              * ∑ g : LowIndDegPoly (F := F) (m := m) (d := d),
                K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB (hatMats S.PB W u (g.eval u)))
        from by ring,
    Finset.sum_sub_distrib, sum_uniform_eq_one]
  linarith

end SimulPair

end Helper

/-! ## Passing from pointwise agreement to equality of polynomials -/

section Agree

open MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

omit [NeZero m] in
/-- **Schwartz--Zippel for two low-individual-degree outcomes.** Distinct polynomials of individual
degree at most `d` agree at a uniform point with probability at most `md/q`. No lower bound on `d`
is needed: both polynomials carry the same degree bound, so the hypothesis
`prob_agree_le_individualDegree` wants is already met. -/
theorem sum_uniform_agree_le
    {p q : LowIndDegPoly (F := F) (m := m) (d := d)} (hne : p.toMv ≠ q.toMv) :
    ∑ u, uniform (Point F m) u * (if p.eval u = q.eval u then (1 : ℝ) else 0)
      ≤ (m : ℝ) * d / Fintype.card F := by
  classical
  have hsz := prob_agree_le_individualDegree hne (LowIndDegPoly.degreeOf_toMv_le p)
    (LowIndDegPoly.degreeOf_toMv_le q)
  have hset : (univ.filter fun u : Point F m => p.eval u = q.eval u) = agree p.toMv q.toMv := by
    ext u
    rw [mem_filter, mem_agree, LowIndDegPoly.eval_toMv, LowIndDegPoly.eval_toMv]
    simp only [mem_univ, true_and]
  simp only [uniform]
  rw [← Finset.mul_sum, Finset.sum_boole, hset, Fintype.card_fun, Fintype.card_fin]
  push_cast at hsz ⊢
  rw [inv_mul_eq_div]
  exact hsz

omit [NeZero m] in
/-- **Restricting a weighted sum to pointwise agreement costs `md/q`**, at every index whose
weight is nonzero and whose two polynomials are distinct. This is display `eq:qld-pulling-12`: the
chain's sum is constrained by an equality of polynomial *values* at the sampled point, and passing
to equality of the polynomials themselves discards only the tuples where distinct polynomials
happen to agree there. The weights are the Born probabilities of a projective family, hence
nonnegative and summing to at most one.

The hypothesis is asked only where the weight is nonzero, which is what lets the same packaging
serve `eq:qld-unitary-8` of `lem:qld-swap` item 2: there the index is a *pair* and the diagonal,
where the two polynomials coincide, is excluded by the weight rather than by the index set. -/
theorem sum_uniform_agree_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → LowIndDegPoly (F := F) (m := m) (d := d)} (w : ι → ℝ)
    (hne : ∀ i, w i ≠ 0 → (p i).toMv ≠ (q i).toMv) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i ≤ 1) :
    ∑ u, uniform (Point F m) u
        * ∑ i ∈ univ.filter fun i => (p i).eval u = (q i).eval u, w i
      ≤ (m : ℝ) * d / Fintype.card F := by
  classical
  have hmd : (0 : ℝ) ≤ (m : ℝ) * d / Fintype.card F := by positivity
  have hswap : (∑ u, uniform (Point F m) u
        * ∑ i ∈ univ.filter fun i => (p i).eval u = (q i).eval u, w i)
      = ∑ i, w i * ∑ u, uniform (Point F m) u
          * (if (p i).eval u = (q i).eval u then (1 : ℝ) else 0) := by
    simp only [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [hswap]
  calc ∑ i, w i * ∑ u, uniform (Point F m) u
          * (if (p i).eval u = (q i).eval u then (1 : ℝ) else 0)
      ≤ ∑ i, w i * ((m : ℝ) * d / Fintype.card F) :=
        Finset.sum_le_sum fun i _ => by
          rcases eq_or_ne (w i) 0 with h0 | h0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (sum_uniform_agree_le (hne i h0)) (hw0 i)
    _ = (∑ i, w i) * ((m : ℝ) * d / Fintype.card F) := by rw [Finset.sum_mul]
    _ ≤ 1 * ((m : ℝ) * d / Fintype.card F) := mul_le_mul_of_nonneg_right hw hmd
    _ = (m : ℝ) * d / Fintype.card F := one_mul _

end Agree

end MIPRE.QLD

end

end


