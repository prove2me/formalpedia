-- Prove2me | Definitions.hex_b9.hex_09.Def_NCTBatch224
-- name    : NCTBatch224
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:50:49.914688+00:00
-- url     : https://prove2.me/theorems/b90980d7-6ed2-5023-93fc-b8fc137a86ce
-- title:
--   The low-degree component of the reduced sampler
-- statement:
--   The sampler asks the low-degree questions with their designated direct answers. Its score comparison supplies the corresponding term in the soundness estimate of the reduced game.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/OutSampler.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.AnswerReduction.LdSampler, MIPRE.Background.Tailored.AnswerReduction.Sound, MIPRE.Background.Tailored.AnswerReduction.Meets.

import Definitions.hex_c3.hex_9b.Def_NCTBatch194
import Definitions.hex_5e.hex_4b.Def_NCTBatch216
import Definitions.hex_8d.hex_c6.Def_NCTBatch188
import Definitions.hex_01.hex_75.Def_NCTBatch173
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_5e.hex_bd.Def_NCTBatch159

/- MIPRE.Background.Tailored.AnswerReduction.LdSampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The low-degree half of the answer-reduced sampler, directly answered

Slice P4h of `planning/aldous-lyons-track.md`: the seeded low-degree test's presentation on the
registers `regs j` (`F_q^{D}`, `D = 2M + 1`: the point, the direction, one seed), downsized along
the Shoup basis and numbered coordinate by coordinate (`ldCl`), as a sampler answered by a
polynomial-time function of its parameters (`CL.DirectSampler`), the right factor of the
answer-reduced typed sampler (`TypedSampler.prodDirect`).

The bits of a vector are its coordinates' Shoup bits, `t` per coordinate (`toBits_ld`): three runs
of `t`-bit blocks, `M` point blocks, `M` direction blocks and one seed block (`blocks1_ldBitsV`).
The MIP* answer reduction answers one copy of the test on such runs (`AnswerReduction.StageProg`,
with six seed blocks there): its run functions `margL`, `linL`, `facL` and their programs are
reused unchanged on the one-copy layout, at offset `0` and length `M` (`ldDesc`), with a split
into `M + M + 1` blocks (`blocks1`). What a query returns, run by run, is `comps1_marginal` and
`comps1_map_*`; `ldAnswer_marginal`, `ldAnswer_linear` and `ldAnswer_factor` are the answers in
bits, and `LdFamily.directSampler` the sampler, for any parameter routine.

The selector is the high bits of the seed (`AnswerReduction.powSel`), which the field
arithmetic programs compute.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset Cost Cost.PolyTimeFun MIPRE.CL MIPRE.CL.CLFun MIPRE.LIDT MIPRE.LIDT.CL MIPRE.SAT
open MIPRE.AnswerReduction.StageProg MIPRE.AnswerReduction.Pcp

/-! ## The components of a vector of the registers -/

section Comps

variable (j : ℕ) {F : Type*} [Field F]

/-- **The three components of a vector of the registers**: the point, the direction, the
seed. -/
def comps1 (x : Fin (D j) → F) : (Fin (2 ^ j) → F) × (Fin (2 ^ j) → F) × F :=
  ((regs j).ptOf x, (regs j).dirOf x, x (regs j).coord)

theorem comps1_add (x y : Fin (D j) → F) : comps1 j (x + y) = comps1 j x + comps1 j y := rfl

theorem comps1_putPt (w : Fin (2 ^ j) → F) : comps1 j ((regs j).putPt w) = (w, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; exact (regs j).putPt_pt w i
  · funext i; exact (regs j).putPt_of_not (fun i' h => (regs j).pt_ne_dir _ _ h) w
  · exact (regs j).putPt_of_not (fun i' h => (regs j).pt_ne_coord _ h) w

theorem comps1_putDir (w : Fin (2 ^ j) → F) : comps1 j ((regs j).putDir w) = (0, w, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; exact (regs j).putDir_of_not (fun i' h => (regs j).pt_ne_dir _ _ h.symm) w
  · funext i; exact (regs j).putDir_dir w i
  · exact (regs j).putDir_of_not (fun i' h => (regs j).dir_ne_coord _ h) w

theorem comps1_proj_coordSet (x : Fin (D j) → F) :
    comps1 j (proj (regs j).coordSet x) = (0, 0, x (regs j).coord) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [comps1, Regs.ptOf, proj_apply, Regs.coordSet, mem_singleton, Pi.zero_apply]
    rw [if_neg ((regs j).pt_ne_coord i)]
  · funext i
    simp only [comps1, Regs.dirOf, proj_apply, Regs.coordSet, mem_singleton, Pi.zero_apply]
    rw [if_neg ((regs j).dir_ne_coord i)]
  · simp [comps1, Regs.coordSet]

variable [Fintype F] [DecidableEq F] {hM : 2 ^ j ∣ Fintype.card F} (S : Sel F (2 ^ j) hM)

/-- The seed component of a line type's first stage. -/
def seedPart1 (τ : Ty) (s : F) : F := if τ = .point then 0 else s

omit [Fintype F] [DecidableEq F] in
theorem comps1_seedLin (τ : Ty) (x : Fin (D j) → F) :
    comps1 j ((regs j).seedLin τ x) = (0, 0, seedPart1 τ (x (regs j).coord)) := by
  rw [Regs.seedLin_apply]
  unfold seedPart1
  split_ifs
  · rfl
  · exact comps1_proj_coordSet j x

theorem comps1_secondLin (τ : Ty) (s : F) (x : Fin (D j) → F) :
    comps1 j ((regs j).secondLin S τ s x) = (0, dirPart (2 ^ j) S τ s ((regs j).dirOf x), 0) := by
  rw [Regs.secondLin_apply]
  unfold dirPart
  split_ifs
  · exact comps1_putDir j _
  · rfl

/-- **The marginals, run by run**: the line's base point on the point run, the cut-down
direction on the direction run for a diagonal line, the seed for a line. -/
theorem comps1_marginal (τ : Ty) {lev : ℕ} (hl : 1 ≤ lev) (x : Fin (D j) → F) :
    comps1 j ((((regs j).pres S τ).truncate lev).eval x) =
      (if 3 ≤ lev then Regs.ptMap S τ (x (regs j).coord)
          (dirPart (2 ^ j) S τ (x (regs j).coord) ((regs j).dirOf x)) ((regs j).ptOf x) else 0,
       if 2 ≤ lev then dirPart (2 ^ j) S τ (x (regs j).coord) ((regs j).dirOf x) else 0,
       seedPart1 τ (x (regs j).coord)) := by
  rcases (show lev = 1 ∨ lev = 2 ∨ 3 ≤ lev by omega) with rfl | rfl | h3
  · rw [Regs.eval_truncate_one, comps1_seedLin]
    simp only [show ¬ (3 ≤ 1) by omega, show ¬ (2 ≤ 1) by omega, ite_false]
  · rw [Regs.eval_truncate_two, comps1_add, comps1_seedLin, comps1_secondLin]
    simp only [show ¬ (3 ≤ 2) by omega, le_refl, ite_true, ite_false, Prod.mk_add_mk, zero_add,
      add_zero]
  · rw [Regs.eval_truncate_three_le _ _ _ h3, Regs.eval_pres, comps1_add, comps1_add,
      comps1_seedLin, comps1_secondLin, comps1_putPt]
    simp only [h3, show 2 ≤ lev by omega, ite_true, Prod.mk_add_mk, zero_add, add_zero]
    rfl

/-- The first stage map, run by run. -/
theorem comps1_map_zero (τ : Ty) (u y : Fin (D j) → F) :
    comps1 j (((regs j).pres S τ).mapOfPrefix 0 u y) = (0, 0, seedPart1 τ (y (regs j).coord)) := by
  rw [Regs.mapOfPrefix_zero]
  exact comps1_seedLin j τ y

/-- The second stage map, run by run. -/
theorem comps1_map_one (τ : Ty) (u y : Fin (D j) → F) :
    comps1 j (((regs j).pres S τ).mapOfPrefix 1 u y) =
      (0, dirPart (2 ^ j) S τ (u (regs j).coord) ((regs j).dirOf y), 0) := by
  rw [Regs.mapOfPrefix_one]
  exact comps1_secondLin j S τ _ y

/-- The third stage map, run by run. -/
theorem comps1_map_two (τ : Ty) (u y : Fin (D j) → F) :
    comps1 j (((regs j).pres S τ).mapOfPrefix 2 u y) =
      (Regs.ptMap S τ (u (regs j).coord) ((regs j).dirOf u) ((regs j).ptOf y), 0, 0) := by
  rw [Regs.mapOfPrefix_two]
  change comps1 j ((regs j).finalLin S τ _ _ y) = _
  rw [Regs.finalLin_apply, comps1_putPt]

end Comps

/-! ## The factor spaces, coordinate by coordinate -/

section Sets

variable (j : ℕ)

theorem mem_coordSet_regs (r : Fin (D j)) :
    r ∈ (regs j).coordSet ↔ (r : ℕ) = 2 * 2 ^ j := by
  simp only [Regs.coordSet, mem_singleton, Fin.ext_iff]
  rfl

theorem mem_dirSet_regs (r : Fin (D j)) :
    r ∈ (regs j).dirSet ↔ 2 ^ j ≤ (r : ℕ) ∧ (r : ℕ) < 2 * 2 ^ j := by
  simp only [Regs.dirSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have := i.2
    change 2 ^ j ≤ 2 ^ j + (i : ℕ) ∧ 2 ^ j + (i : ℕ) < 2 * 2 ^ j
    omega
  · intro h
    refine ⟨⟨r - 2 ^ j, by omega⟩, Fin.ext ?_⟩
    change 2 ^ j + ((r : ℕ) - 2 ^ j) = r
    omega

theorem mem_finalSet_regs (r : Fin (D j)) : r ∈ (regs j).finalSet ↔ (r : ℕ) < 2 ^ j := by
  simp only [Regs.finalSet, mem_sdiff, mem_univ, true_and, mem_coordSet_regs, mem_dirSet_regs]
  have := r.2
  simp only [D] at this
  omega

end Sets

/-! ## The bits of a vector of the registers -/

section Bits

variable (j : ℕ) (t : ℕ) (ht : 1 ≤ t)

local notation "E" => shoupBinField t ht

/-- **The Shoup bits of a vector of the registers**, coordinate by coordinate. -/
def ldBitsV (v : Fin (D j) → (E).carrier) : BitStr := ((E).vecBits v).flatten

theorem finProdFinEquiv_symm_mk (r : Fin (D j)) (b : Fin t) (h : (r : ℕ) * t + b < D j * t) :
    (finProdFinEquiv : Fin (D j) × Fin t ≃ Fin (D j * t)).symm ⟨r * t + b, h⟩ = (r, b) := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [finProdFinEquiv]; ring)

/-- **The bits of the downsized vector** are its coordinates' Shoup bits, in order. -/
theorem toBits_ld (v : Fin (D j) → (E).carrier) :
    CL.toBits (reindexEquiv finProdFinEquiv (downsizeEquiv (shoupPowerBasis t ht) v)) =
      ldBitsV j t ht v := by
  simp only [CL.toBits, ldBitsV, BinField.vecBits]
  rw [List.ofFn_mul, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext r
  simp only [Function.comp_apply]
  rw [← repr_shoup ht]
  congr 1
  funext b
  rw [reindexEquiv_apply, finProdFinEquiv_symm_mk, downsizeEquiv_apply]

theorem ofBits_ld (v : Fin (D j) → (E).carrier) :
    ofBits (D j * t) (ldBitsV j t ht v) =
      reindexEquiv finProdFinEquiv (downsizeEquiv (shoupPowerBasis t ht) v) := by
  rw [← toBits_ld, ofBits_toBits]

/-- Every bit string of the right length is the bits of a vector of the registers. -/
theorem exists_ldBitsV {z : BitStr} (hz : z.length = D j * t) :
    ∃ v : Fin (D j) → (E).carrier, z = ldBitsV j t ht v := by
  refine ⟨(downsizeEquiv (shoupPowerBasis t ht)).symm
    ((reindexEquiv finProdFinEquiv).symm (ofBits _ z)), ?_⟩
  rw [← toBits_ld, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, toBits_ofBits hz]

/-- **The bits of a vector are its three runs of blocks.** -/
theorem vecBits_regs (v : Fin (D j) → (E).carrier) :
    (E).vecBits v = (E).vecBits ((regs j).ptOf v) ++ (E).vecBits ((regs j).dirOf v) ++
      [(E).toBits (v (regs j).coord)] := by
  rw [vecBits_eq_ofFn ht, vecBits_eq_ofFn ht, vecBits_eq_ofFn ht]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_singleton, D]
    omega
  · intro i h1 h2
    simp only [List.length_ofFn, D] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
      List.getElem_singleton]
    by_cases ha : i < 2 ^ j
    · rw [dif_pos (by omega), dif_pos ha]
      rfl
    · by_cases hb : i < 2 ^ j + 2 ^ j
      · rw [dif_pos hb, dif_neg ha]
        simp only [Regs.dirOf, regs]
        congr 2
        exact Fin.ext (by simp only; omega)
      · rw [dif_neg hb]
        simp only [regs]
        congr 2
        exact Fin.ext (by simp only; omega)

/-- **The three runs of a bit string** of `M + M + 1` blocks of `k` bits. -/
def blocks1 (k m' : Unary) (z : BitStr) : Blocks :=
  let l := Introspection.BinaryBlock.splitBlocks (m'.length + (m'.length + 1)) k.length z
  (l.take m'.length, (l.drop m'.length).take m'.length, (l.drop m'.length).drop m'.length)

theorem blocks1_ldBitsV (v : Fin (D j) → (E).carrier) :
    blocks1 (unary t) (unary (2 ^ j)) (ldBitsV j t ht v) =
      ((E).vecBits ((regs j).ptOf v), (E).vecBits ((regs j).dirOf v),
        [(E).toBits (v (regs j).coord)]) := by
  have hL : ((E).vecBits ((regs j).ptOf v) ++ (E).vecBits ((regs j).dirOf v) ++
      [(E).toBits (v (regs j).coord)]).length = 2 ^ j + (2 ^ j + 1) := by
    simp only [List.length_append, BinField.length_vecBits, List.length_singleton]; ring
  have hw : ∀ b ∈ (E).vecBits ((regs j).ptOf v) ++ (E).vecBits ((regs j).dirOf v) ++
      [(E).toBits (v (regs j).coord)], b.length = t := by
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | hb) | rfl
    · exact (E).width_vecBits _ hb
    · exact (E).width_vecBits _ hb
    · exact (E).length_toBits _
  have hs := Introspection.BinaryBlock.splitBlocks_flatten t _ hw
  rw [hL] at hs
  simp only [blocks1, length_unary, ldBitsV, vecBits_regs]
  rw [hs, List.append_assoc]
  simp only [List.take_left' (BinField.length_vecBits _ _),
    List.drop_left' (BinField.length_vecBits _ _)]

/-- The indicator bits of a set of coordinates of the registers, `k` per coordinate. -/
def ldInd (k : ℕ) (F : Finset (Fin (D j))) : BitStr :=
  (List.ofFn fun r => List.replicate k (decide (r ∈ F))).flatten

theorem ldInd_eq_bitsOf (k : ℕ) (F : Finset (Fin (D j))) :
    ldInd j k F = bitsOf (List.ofFn (fun r => List.replicate k (decide ((regs j).pt r ∈ F))),
      List.ofFn (fun r => List.replicate k (decide ((regs j).dir r ∈ F))),
      [List.replicate k (decide ((regs j).coord ∈ F))]) := by
  rw [ldInd, bitsOf]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_singleton, D]
    omega
  · intro i h1 h2
    simp only [List.length_ofFn, D] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
      List.getElem_singleton]
    by_cases ha : i < 2 ^ j
    · rw [dif_pos (by omega), dif_pos ha]
      rfl
    · by_cases hb : i < 2 ^ j + 2 ^ j
      · rw [dif_pos hb, dif_neg ha]
        simp only [regs]
        congr 3
        exact Fin.ext (by simp only; omega)
      · rw [dif_neg hb]
        simp only [regs]
        congr 3
        exact Fin.ext (by simp only; omega)

end Bits

/-! ## The downsized presentation in bits -/

section Downsized

variable {j : ℕ} {t : ℕ} {ht : 1 ≤ t} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  (S : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM)

theorem toBits_eval_truncate_ldCl (τ : Ty) (lev : ℕ) (v : Fin (D j) → Fq t ht) :
    CL.toBits (((ldCl t ht S τ).truncate lev).eval (ofBits _ (ldBitsV j t ht v))) =
      ldBitsV j t ht ((((regs j).pres S τ).truncate lev).eval v) := by
  rw [ofBits_ld, ldCl, truncate_reindex, eval_reindex, eval_truncate_downsize, toBits_ld]

theorem toBits_mapOfPrefix_ldCl (τ : Ty) (lev : ℕ) (u y : Fin (D j) → Fq t ht) :
    CL.toBits ((ldCl t ht S τ).mapOfPrefix lev (ofBits _ (ldBitsV j t ht u))
      (ofBits _ (ldBitsV j t ht y))) =
      ldBitsV j t ht (((regs j).pres S τ).mapOfPrefix lev u y) := by
  rw [ofBits_ld, ofBits_ld, ldCl, mapOfPrefix_reindex,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, mapOfPrefix_downsize, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.restrictScalars_apply, toBits_ld]

theorem indicatorBits_factorOfPrefix_ldCl (τ : Ty) (lev : ℕ) (u : Fin (D j) → Fq t ht) :
    indicatorBits ((ldCl t ht S τ).factorOfPrefix lev (ofBits _ (ldBitsV j t ht u))) =
      ldInd j t (((regs j).pres S τ).factorOfPrefix lev u) := by
  rw [ofBits_ld, ldCl, factorOfPrefix_reindex, factorOfPrefix_downsize, indicatorBits, ldInd,
    List.ofFn_mul]
  congr 1
  apply List.ofFn_inj.mpr
  funext r
  rw [← List.ofFn_const]
  apply List.ofFn_inj.mpr
  funext b
  congr 1
  rw [Finset.mem_map_equiv, finProdFinEquiv_symm_mk, Finset.mem_product]
  simp

end Downsized

/-! ## The answers of the one-copy test -/

section Answer

/-- The copy's description: offset `0`, length `M = 2^j`, selector width `j`, seed `0`. -/
def ldDesc (j : ℕ) : Desc := (unary 0, unary (2 ^ j), unary j, unary 0)

/-- **The answer of the one-copy test** to a query of kind `kind` at level `lev` with vectors
`u`, `y`: the MIP* answer reduction's run functions on runs of `M + M + 1` blocks. -/
def ldAnswer (k : Unary) (d : Desc) (τ : ℕ) (m' : Unary) (kind lev : ℕ) (u y : BitStr) :
    BitStr :=
  if kind = 1 then bitsOf (margL k d τ lev (blocks1 k m' u))
  else if kind = 2 then bitsOf (linL k d τ lev (blocks1 k m' u) (blocks1 k m' y))
  else if kind = 3 then bitsOf (facL k d lev (blocks1 k m' u))
  else []

theorem sliceL_zero_full {α : Type*} (l : List α) {N : ℕ} (hl : l.length = N) :
    sliceL 0 N l = l := by
  simp [sliceL, ← hl]

theorem placeL_zero_full {α : Type*} (fill : α) (w l : List α) (h : w.length = l.length) :
    placeL fill 0 w l = w := by
  simp only [placeL, List.take_zero, List.map_nil, List.nil_append, zero_add, h,
    List.drop_length, List.append_nil]

theorem placeL_zero_one {α : Type*} (fill a b : α) : placeL fill 0 [a] [b] = [a] :=
  placeL_zero_full fill [a] [b] rfl

variable {j t : ℕ} {ht : 1 ≤ t}

local notation "EA" => shoupBinField t ht

theorem ldBitsV_eq_bitsOf (v : Fin (D j) → (EA).carrier) :
    ldBitsV j t ht v = bitsOf ((EA).vecBits ((regs j).ptOf v), (EA).vecBits ((regs j).dirOf v),
      [(EA).toBits (v (regs j).coord)]) := by
  rw [ldBitsV, vecBits_regs]
  rfl

theorem seedOf_ldDesc (s : (EA).carrier) : seedOf (ldDesc j) [(EA).toBits s] = (EA).toBits s := by
  simp [seedOf, ldDesc]

theorem zeroed_one (a : BitStr) : zeroed (unary t) [a] = [(EA).toBits 0] := by
  simp only [zeroed, List.map_cons, List.map_nil, zb_eq ht]

theorem seedOut_ldDesc (τ : Ty) (s s' : (EA).carrier) :
    seedOut (unary t) (ldDesc j) (tyNat τ) ((EA).toBits s) [(EA).toBits s'] =
      [(EA).toBits (seedPart1 τ s)] := by
  unfold seedOut seedPart1
  cases τ
  · simp only [tyNat, ite_true]
    exact zeroed_one _
  · simp only [tyNat, show (1 : ℕ) ≠ 0 by decide, ite_false, reduceCtorEq, ldDesc, length_unary]
    exact placeL_zero_full _ _ _ rfl
  · simp only [tyNat, show (2 : ℕ) ≠ 0 by decide, ite_false, reduceCtorEq, ldDesc, length_unary]
    exact placeL_zero_full _ _ _ rfl

variable [NeZero (2 ^ j)] {hsz : 2 ^ j ∣ Fintype.card (shoupBinField t ht).carrier}
  (S : Sel (shoupBinField t ht).carrier (2 ^ j) hsz) (hjw : j ≤ t)
  (hχ : ∀ a, (S.χ a : ℕ) = (Introspection.SeedProgram.selector (shoupBinField t ht) j hjw a : ℕ))

include hjw hχ in
theorem selDirL_ldDesc (s : (EA).carrier) (w : Fin (2 ^ j) → (EA).carrier) :
    selDirL (unary t) (ldDesc j) ((EA).toBits s) ((EA).vecBits w) =
      (EA).vecBits (zeroBelow (S.χ s) w) :=
  selDirL_vecBits ht 0 (2 ^ j) j 0 S hjw hχ s w

include hjw hχ in
theorem ptMapL_ldDesc (τ : Ty) (s : (EA).carrier) (dir w : Fin (2 ^ j) → (EA).carrier) :
    ptMapL (unary t) (ldDesc j) (tyNat τ) ((EA).toBits s) ((EA).vecBits dir) ((EA).vecBits w) =
      (EA).vecBits (Regs.ptMap S τ s dir w) :=
  ptMapL_vecBits ht 0 (2 ^ j) j 0 S hjw hχ τ s dir w

include hjw hχ in
theorem ptOut_ldDesc (τ : Ty) (s : (EA).carrier) (dir pts : Fin (2 ^ j) → (EA).carrier) :
    ptOut (unary t) (ldDesc j) (tyNat τ) ((EA).toBits s) ((EA).vecBits dir) ((EA).vecBits pts) =
      (EA).vecBits (Regs.ptMap S τ s dir pts) := by
  have h0 : (ldDesc j).1.length = 0 := by simp [ldDesc]
  have h1 : (ldDesc j).2.1.length = 2 ^ j := by simp [ldDesc]
  rw [ptOut, h0, h1, sliceL_zero_full _ (BinField.length_vecBits _ _),
    ptMapL_ldDesc S hjw hχ]
  exact placeL_zero_full _ _ _ (by simp [BinField.length_vecBits])

include hjw hχ in
theorem dirOut_ldDesc (τ : Ty) (s : (EA).carrier) (dirs : Fin (2 ^ j) → (EA).carrier) :
    dirOut (unary t) (ldDesc j) (tyNat τ) ((EA).toBits s) ((EA).vecBits dirs) =
      (EA).vecBits (dirPart (2 ^ j) S τ s dirs) := by
  have h0 : (ldDesc j).1.length = 0 := by simp [ldDesc]
  have h1 : (ldDesc j).2.1.length = 2 ^ j := by simp [ldDesc]
  unfold dirOut dirPart
  cases τ
  · simp only [tyNat, show (0 : ℕ) ≠ 2 by decide, ite_false, reduceCtorEq]
    exact zeroed_vecBits ht _
  · simp only [tyNat, show (1 : ℕ) ≠ 2 by decide, ite_false, reduceCtorEq]
    exact zeroed_vecBits ht _
  · simp only [tyNat, ite_true]
    rw [h0, h1, sliceL_zero_full _ (BinField.length_vecBits _ _), selDirL_ldDesc S hjw hχ]
    exact placeL_zero_full _ _ _ (by simp [BinField.length_vecBits])

include hjw hχ in
/-- **The marginals of the one-copy test**, in bits. -/
theorem ldAnswer_marginal (τ : Ty) {lev : ℕ} (hl : 1 ≤ lev) (v : Fin (D j) → (EA).carrier)
    (y : BitStr) :
    ldAnswer (unary t) (ldDesc j) (tyNat τ) (unary (2 ^ j)) 1 lev (ldBitsV j t ht v) y =
      ldBitsV j t ht ((((regs j).pres S τ).truncate lev).eval v) := by
  have hc := comps1_marginal j S τ hl v
  simp only [comps1, Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  rw [ldBitsV_eq_bitsOf ((((regs j).pres S τ).truncate lev).eval v), h1, h2, h3]
  simp only [ldAnswer, ite_true, blocks1_ldBitsV, margL, seedOf_ldDesc]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    split_ifs with h3j
    · have h0 : (ldDesc j).1.length = 0 := by simp [ldDesc]
      have h1' : (ldDesc j).2.1.length = 2 ^ j := by simp [ldDesc]
      rw [h0, h1', sliceL_zero_full _ (BinField.length_vecBits _ _), selDirL_ldDesc S hjw hχ,
        ptOut_ldDesc S hjw hχ, dirPart_ptMap ht (2 ^ j) S]
    · exact zeroed_vecBits ht _
  · simp only
    split_ifs with h2j
    · exact dirOut_ldDesc S hjw hχ τ _ _
    · exact zeroed_vecBits ht _
  · exact seedOut_ldDesc τ _ _

include hjw hχ in
/-- **The stage maps of the one-copy test**, in bits. -/
theorem ldAnswer_linear (τ : Ty) {lev : ℕ} (hl : 1 ≤ lev) (u y : Fin (D j) → (EA).carrier) :
    ldAnswer (unary t) (ldDesc j) (tyNat τ) (unary (2 ^ j)) 2 lev (ldBitsV j t ht u)
        (ldBitsV j t ht y) =
      ldBitsV j t ht (((regs j).pres S τ).mapOfPrefix (lev - 1) u y) := by
  rw [ldBitsV_eq_bitsOf (((regs j).pres S τ).mapOfPrefix (lev - 1) u y)]
  simp only [ldAnswer, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, blocks1_ldBitsV, linL]
  rcases (show lev = 1 ∨ lev = 2 ∨ lev = 3 ∨ 4 ≤ lev by omega) with rfl | rfl | rfl | h4
  · have hc := comps1_map_zero j S τ u y
    simp only [comps1, Prod.mk.injEq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [Nat.sub_self, h1, h2, h3, ite_true, seedOf_ldDesc, zeroed_vecBits ht,
      seedOut_ldDesc]
  · have hc := comps1_map_one j S τ u y
    simp only [comps1, Prod.mk.injEq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [show 2 - 1 = 1 from rfl, h1, h2, h3, show (2 : ℕ) ≠ 1 by decide, ite_false,
      ite_true, seedOf_ldDesc, zeroed_vecBits ht, dirOut_ldDesc S hjw hχ, zeroed_one (ht := ht)]
  · have hc := comps1_map_two j S τ u y
    simp only [comps1, Prod.mk.injEq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have h0 : (ldDesc j).1.length = 0 := by simp [ldDesc]
    have h1' : (ldDesc j).2.1.length = 2 ^ j := by simp [ldDesc]
    simp only [show 3 - 1 = 2 from rfl, h1, h2, h3, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true, seedOf_ldDesc, zeroed_vecBits ht,
      zeroed_one (ht := ht), h0, h1', sliceL_zero_full _ (BinField.length_vecBits _ _),
      ptOut_ldDesc S hjw hχ]
  · rw [Regs.mapOfPrefix_three_le _ _ _ (by omega)]
    simp only [show lev ≠ 1 by omega, show lev ≠ 2 by omega, show lev ≠ 3 by omega, ite_false,
      zeroed_vecBits ht, zeroed_one (ht := ht), LinearMap.zero_apply]
    rfl

omit [NeZero (2 ^ j)] in
theorem pt_mem_sets (r : Fin (2 ^ j)) :
    (regs j).pt r ∉ (regs j).coordSet ∧ (regs j).pt r ∉ (regs j).dirSet ∧
      (regs j).pt r ∈ (regs j).finalSet := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_coordSet_regs]; change (r : ℕ) ≠ 2 * 2 ^ j; omega
  · rw [mem_dirSet_regs]; change ¬ (2 ^ j ≤ (r : ℕ) ∧ _); omega
  · rw [mem_finalSet_regs]; exact r.2

omit [NeZero (2 ^ j)] in
theorem dir_mem_sets (r : Fin (2 ^ j)) :
    (regs j).dir r ∉ (regs j).coordSet ∧ (regs j).dir r ∈ (regs j).dirSet ∧
      (regs j).dir r ∉ (regs j).finalSet := by
  refine ⟨?_, (regs j).dir_mem_dirSet r, ?_⟩
  · rw [mem_coordSet_regs]; change 2 ^ j + (r : ℕ) ≠ 2 * 2 ^ j; omega
  · rw [mem_finalSet_regs]; change ¬ (2 ^ j + (r : ℕ) < 2 ^ j); omega

omit [NeZero (2 ^ j)] in
theorem coord_mem_sets :
    (regs j).coord ∈ (regs j).coordSet ∧ (regs j).coord ∉ (regs j).dirSet ∧
      (regs j).coord ∉ (regs j).finalSet := by
  refine ⟨(regs j).coord_mem_coordSet, ?_, ?_⟩
  · rw [mem_dirSet_regs]; change ¬ (2 ^ j ≤ 2 * 2 ^ j ∧ 2 * 2 ^ j < 2 * 2 ^ j); omega
  · rw [mem_finalSet_regs]; change ¬ (2 * 2 ^ j < 2 ^ j); omega

/-- **The factor spaces of the one-copy test**, in indicator bits. -/
theorem ldAnswer_factor (τ : Ty) {lev : ℕ} (hl : 1 ≤ lev) (u : Fin (D j) → (EA).carrier)
    (y : BitStr) :
    ldAnswer (unary t) (ldDesc j) (tyNat τ) (unary (2 ^ j)) 3 lev (ldBitsV j t ht u) y =
      ldInd j t (((regs j).pres S τ).factorOfPrefix (lev - 1) u) := by
  rw [ldInd_eq_bitsOf]
  simp only [ldAnswer, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false,
    ite_true, blocks1_ldBitsV, facL]
  have h0 : (ldDesc j).1.length = 0 := by simp [ldDesc]
  have h1 : (ldDesc j).2.1.length = 2 ^ j := by simp [ldDesc]
  have h3 : (ldDesc j).2.2.2.length = 0 := by simp [ldDesc]
  rcases (show lev = 1 ∨ lev = 2 ∨ lev = 3 ∨ 4 ≤ lev by omega) with rfl | rfl | rfl | h4
  · simp only [Nat.sub_self, Regs.factorOfPrefix_zero, ite_true, h3,
      fun r => (pt_mem_sets (j := j) r).1, fun r => (dir_mem_sets (j := j) r).1,
      coord_mem_sets.1, decide_false, decide_true, blk_eq]
    rw [placeL_zero_one]
    simp only [List.map_const', BinField.length_vecBits, List.ofFn_const]
  · simp only [show 2 - 1 = 1 from rfl, Regs.factorOfPrefix_one, show (2 : ℕ) ≠ 1 by decide,
      ite_false, ite_true, h0, h1, fun r => (pt_mem_sets (j := j) r).2.1,
      fun r => (dir_mem_sets (j := j) r).2.1, coord_mem_sets.2.1, decide_false, decide_true,
      blk_eq, List.map_cons, List.map_nil]
    rw [placeL_zero_full _ _ _ (by simp [BinField.length_vecBits])]
    simp only [List.map_const', BinField.length_vecBits, List.ofFn_const]
  · simp only [show 3 - 1 = 2 from rfl, Regs.factorOfPrefix_two, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true, h0, h1, h3,
      fun r => (pt_mem_sets (j := j) r).2.2, fun r => (dir_mem_sets (j := j) r).2.2,
      coord_mem_sets.2.2, decide_false, decide_true, blk_eq]
    rw [placeL_zero_full _ _ _ (by simp [BinField.length_vecBits]), placeL_zero_one]
    simp only [List.map_const', BinField.length_vecBits, List.ofFn_const]
  · rw [Regs.factorOfPrefix_three_le _ _ _ (by omega)]
    simp only [show lev ≠ 1 by omega, show lev ≠ 2 by omega, show lev ≠ 3 by omega, ite_false,
      Finset.notMem_empty, decide_false, blk_eq, List.map_cons, List.map_nil,
      List.map_const', BinField.length_vecBits, List.ofFn_const]

end Answer

/-! ## The program -/

section Prog

/-- The three runs of the input's `u` or `y`, as a program. -/
def blocks1P (z : PolyTimeFun Input BitStr) : PolyTimeFun Input Blocks :=
  let n := ap₂ append mI (ap₂ append mI (const (unary 1)))
  let l := Introspection.BinaryBlock.splitBlocksProg.comp (n.pair (kI.pair z))
  (take.comp (l.pair mI)).pair ((take.comp ((drop.comp (l.pair mI)).pair mI)).pair
    (drop.comp ((drop.comp (l.pair mI)).pair mI)))

theorem blocks1P_apply (z : PolyTimeFun Input BitStr) (x : Input) :
    blocks1P z x = blocks1 (kI x) (mI x) (z x) := by
  simp only [blocks1P, blocks1, pair_apply, comp_apply, take_apply, drop_apply, ap₂_apply,
    append_apply, const_apply, Introspection.BinaryBlock.splitBlocksProg_apply,
    List.length_append, length_unary]

/-- **The program of the one-copy test.** -/
def ldProg : PolyTimeFun Input BitStr :=
  ite (isKind 1) (bitsP (margP (blocks1P uI)))
    (ite (isKind 2) (bitsP (linP (blocks1P uI) (blocks1P yI)))
      (ite (isKind 3) (bitsP (facP (blocks1P uI))) (const [])))

theorem ldProg_apply (k : Unary) (d : Desc) (τ : ℕ) (m' : Unary) (kind lev : ℕ) (u y : BitStr) :
    ldProg (k, d, τ, m', kind, lev, u, y) = ldAnswer k d τ m' kind lev u y := by
  simp only [ldProg, ldAnswer, PolyTimeFun.ite_apply, isKind, ap₂_apply,
    SAT.ArrayProg.eqNat_apply, kindI, comp_apply, fst_apply, snd_apply, const_apply,
    decide_eq_true_eq, bitsP_apply, margP_apply, linP_apply, facP_apply, blocks1P_apply]
  rfl

/-- The field width, read off the parameters. -/
def kL : PolyTimeFun DirectInput Unary :=
  AnswerReduction.readU.comp (treeHead.comp AnswerReduction.pdI)
/-- The register length `M`, read off the parameters. -/
def mL : PolyTimeFun DirectInput Unary :=
  AnswerReduction.readU.comp (treeHead.comp (treeTail.comp AnswerReduction.pdI))
/-- The copy's description, read off the parameters. -/
def dL : PolyTimeFun DirectInput Desc :=
  AnswerReduction.readDesc.comp (treeTail.comp (treeTail.comp AnswerReduction.pdI))
/-- The test type's number, read off the type. -/
def τL : PolyTimeFun DirectInput ℕ := Detyping.Program.readNat.comp AnswerReduction.tagI

/-- The one-copy program's input, read off a direct query. -/
def ldAssemble : PolyTimeFun DirectInput Input :=
  kL.pair (dL.pair (τL.pair (mL.pair (AnswerReduction.kindA.pair (AnswerReduction.jA.pair
    (AnswerReduction.uA.pair AnswerReduction.yA))))))

/-- **The answer program** of the low-degree half: the one-copy program on the parameters. -/
def ldAnswerProg : PolyTimeFun DirectInput BitStr := ldProg.comp ldAssemble

/-- The dimension program: `(2M + 1) k` in unary. -/
def ldDimProg : PolyTimeFun Data Unary :=
  LowDegree.DegreeArithmetic.mulUnaryProg.comp
    ((ap₂ append (AnswerReduction.readU.comp (treeHead.comp treeTail)) (ap₂ append
      (AnswerReduction.readU.comp (treeHead.comp treeTail)) (const (unary 1)))).pair
      (AnswerReduction.readU.comp treeHead))

end Prog

/-! ## The low-degree half as a directly answered sampler -/

/-- **A family of parameters of the low-degree half**: the field width `t`, with `q = 2^t`, and
the selector width `j ≤ t`, with `M = 2^j` variables. -/
structure LdFamily where
  /-- The field width. -/
  t : ℕ → ℕ
  ht : ∀ n, 1 ≤ t n
  /-- The selector width, `log₂ M`. -/
  j : ℕ → ℕ
  hjt : ∀ n, j n ≤ t n

namespace LdFamily

variable (F : LdFamily) (n : ℕ)

theorem dvd : 2 ^ F.j n ∣ Fintype.card (Fq (F.t n) (F.ht n)) :=
  AnswerReduction.pow_dvd_card _ _ _ _ rfl (F.hjt n)

/-- The selector at index `n`: the high `j` bits of the seed. -/
def sel : LIDT.CL.Sel (Fq (F.t n) (F.ht n)) (2 ^ F.j n) (F.dvd n) :=
  AnswerReduction.powSel (F.t n) (F.ht n) (2 ^ F.j n) (F.j n) rfl (F.hjt n)

/-- The CL functions at index `n`: the presentation of the type, downsized and numbered. -/
def cl (τ : LIDT.CL.Ty) : CLFun 𝔽₂ (Fin (D (F.j n) * F.t n)) 3 :=
  ldCl (F.t n) (F.ht n) (F.sel n) τ

/-- **The parameters at index `n`**: `t` and `M` and the copy's description, in unary. -/
def pd : Data :=
  encode ((unary (F.t n), unary (2 ^ F.j n), ldDesc (F.j n)) : Unary × Unary × Desc)

theorem ldAnswerProg_apply (τ : LIDT.CL.Ty) (kind lev : ℕ) (u y : BitStr) :
    ldAnswerProg (F.pd n, encode τ, kind, lev, u, y) =
      ldAnswer (unary (F.t n)) (ldDesc (F.j n)) (tyNat τ) (unary (2 ^ F.j n)) kind lev u y := by
  rw [ldAnswerProg, comp_apply, ← ldProg_apply]
  congr 1
  have hτ : Detyping.Program.readNat (encode τ) = tyNat τ :=
    Detyping.Program.readNat_encode (tyNat τ)
  simp only [ldAssemble, pair_apply, kL, mL, dL, τL, AnswerReduction.pdI, AnswerReduction.tagI,
    AnswerReduction.kindA, AnswerReduction.jA, AnswerReduction.uA, AnswerReduction.yA,
    comp_apply, fst_apply, snd_apply, pd, encode_prod, treeHead_cons, treeTail_cons,
    AnswerReduction.readU_encode, AnswerReduction.readDesc_encode, hτ]

theorem ldDimProg_pd : (ldDimProg (F.pd n)).length = D (F.j n) * F.t n := by
  simp only [ldDimProg, comp_apply, pair_apply, ap₂_apply, append_apply, const_apply, pd,
    encode_prod, treeHead_cons, treeTail_cons, AnswerReduction.readU_encode,
    LowDegree.DegreeArithmetic.mulUnaryProg_apply, length_unary, List.length_append, D]
  ring

theorem exists_ldBitsV_of_toBits {lev : ℕ} (τ : LIDT.CL.Ty)
    (x : Fin (D (F.j n) * F.t n) → 𝔽₂) :
    ∃ u, CL.toBits (((F.cl n τ).truncate lev).eval x) = ldBitsV (F.j n) (F.t n) (F.ht n) u :=
  exists_ldBitsV _ _ _ (length_toBits _)

/-- **The low-degree half of the answer-reduced sampler**, directly answered, given a routine
computing its parameters. -/
def directSampler (pp : Prog) (hpp : pp.WellScoped 1)
    (hruns : ∀ n, ∃ t, pp.Runs (encode n) (F.pd n) t) : DirectSampler 3 LIDT.CL.Ty where
  parProg := pp
  parProg_closed := hpp
  pd := F.pd
  parProg_runs := hruns
  dim n := D (F.j n) * F.t n
  cl := F.cl
  cl_exactlyOn n τ := ldCl_exactlyOn (F.sel n) τ
  dimProg := ldDimProg
  dimProg_eq := F.ldDimProg_pd
  answer := ldAnswerProg
  answer_marginal n τ lev z hl hz := by
    obtain ⟨v, rfl⟩ := exists_ldBitsV (F.j n) (F.t n) (F.ht n) hz
    rw [F.ldAnswerProg_apply n τ, ldAnswer_marginal (F.sel n) (F.hjt n)
      (AnswerReduction.powSel_χ _ _ _ _ _ _) τ hl v]
    exact (toBits_eval_truncate_ldCl (F.sel n) τ lev v).symm
  answer_linear n τ lev u y hl hu hy := by
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨u', hu'⟩ := F.exists_ldBitsV_of_toBits n (lev := lev - 1) τ x
    obtain ⟨y', rfl⟩ := exists_ldBitsV (F.j n) (F.t n) (F.ht n) hy
    rw [hu', F.ldAnswerProg_apply n τ, ldAnswer_linear (F.sel n) (F.hjt n)
      (AnswerReduction.powSel_χ _ _ _ _ _ _) τ hl u' y']
    exact (toBits_mapOfPrefix_ldCl (F.sel n) τ (lev - 1) u' y').symm
  answer_factor n τ lev u hl hu := by
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨u', hu'⟩ := F.exists_ldBitsV_of_toBits n (lev := lev - 1) τ x
    rw [hu', F.ldAnswerProg_apply n τ, ldAnswer_factor (F.sel n) τ hl u']
    exact (indicatorBits_factorOfPrefix_ldCl (F.sel n) τ (lev - 1) u').symm

end LdFamily

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.Sound -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Soundness of the answer-reduced game

Slice P4e of `planning/aldous-lyons-track.md`: the soundness clause of
prop:completeness_soundness_combi_ans_red (II:10487), at one index of the input. If the
answer-reduced game presented by the typed data `tdata`, on any answer-reduced sampler, has
`val* > 1 - ε`, then `val*(𝒱_n) ≥ 1 - 24 √(errAR (16⁹ ε))` (`valStar_ar_sound`).

The chain:

1. the presented game's `val*` is at most the detyped game's (`valStar_presented_le`), whose
   typed game has `val*` above `1 - 16⁹ ε` (`CL.Detyping.quantumValue_typedGame_ge`);
2. a projective strategy `T` of a tensor-product model near that value, in which the seeded
   low-degree test is sound (`LIDT.Simul.approxSoundIn_tensor`);
3. the decoded strategy of `SoundDecoded`, which fails the typed oracularized game of the input at
   most `errAR` of `T`'s failure (`one_sub_value_decoded_le`): the nine pairs of roles at a seed
   (`sum_roles_condFail_le`), summed over the seeds;
4. oracularization's soundness (`ValueModel.OracularSound`), the typed oracularized game being
   at most the oracularization (`SeededGame.val_typedGame_le`), and the oracularized input's game
   being the input's (`inCL_toGame`).

`errAR` is explicit in the errors of the seeded test's soundness (`dS`) and the field size; P4i
bounds it by the contract's `AnswerReduction.delta`.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset Cost MIPRE.CL MIPRE.SAT MIPRE.LIDT

/-! ## The error -/

section Error

variable (t : ℕ) (ht : 1 ≤ t) (j d : ℕ) (L : PcpDims)

/-- **The error of the answer-reduced game's soundness**, at typed failure `θ`: the outcomes of the
oracle that are not block-local or pass the proof check sparsely, the two polynomial
measurements' disagreements at each role, and the agreement of the isolated roles' polynomials
with the oracle's. -/
def errAR (θ : ℝ) : ℝ :=
  6 * (2 * 2 ^ j * (12 * dS t ht j d L .oracle (9 * θ) + 1782 * θ)
      + (2 * dS t ht j d L .oracle (9 * θ) + 162 * θ))
    + 4 * dS t ht j d L .oracle (9 * θ) + dS t ht j d L .alice (9 * θ)
    + dS t ht j d L .bob (9 * θ) + 2 * errP t ht j d L .alice θ + 2 * errP t ht j d L .bob θ

variable {t ht j d L}

theorem deltaSim_mono {q m d r : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Simul.deltaSim q m d r x ≤ Simul.deltaSim q m d r y := by
  unfold Simul.deltaSim
  have hA : 0 ≤ Simul.simA * ((d * m * r : ℕ) : ℝ) ^ Simul.simA := by
    have := Simul.forty_le_simA
    positivity
  have h := Real.rpow_le_rpow hx hxy clB_pos.le
  exact mul_le_mul_of_nonneg_left (by linarith) hA

theorem dS_mono (r : Role) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    dS t ht j d L r x ≤ dS t ht j d L r y :=
  deltaSim_mono hx hxy

theorem errP_mono (r : Role) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    errP t ht j d L r x ≤ errP t ht j d L r y := by
  unfold errP
  have h1 := dS_mono (t := t) (ht := ht) (j := j) (d := d) (L := L) r
    (by linarith : 0 ≤ 9 * x) (by linarith : 9 * x ≤ 9 * y)
  have h2 := dS_mono (t := t) (ht := ht) (j := j) (d := d) (L := L) .oracle
    (by linarith : 0 ≤ 9 * x) (by linarith : 9 * x ≤ 9 * y)
  nlinarith

/-- **The error grows strictly with the typed failure.** -/
theorem errAR_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    errAR t ht j d L x < errAR t ht j d L y := by
  unfold errAR
  have h9 : 9 * x ≤ 9 * y := by linarith
  have h90 : 0 ≤ 9 * x := by linarith
  have hO := dS_mono (t := t) (ht := ht) (j := j) (d := d) (L := L) .oracle h90 h9
  have hA := dS_mono (t := t) (ht := ht) (j := j) (d := d) (L := L) .alice h90 h9
  have hB := dS_mono (t := t) (ht := ht) (j := j) (d := d) (L := L) .bob h90 h9
  have hPA := errP_mono (t := t) (ht := ht) (j := j) (d := d) (L := L) .alice hx hxy.le
  have hPB := errP_mono (t := t) (ht := ht) (j := j) (d := d) (L := L) .bob hx hxy.le
  have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

theorem errAR_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ errAR t ht j d L x := by
  unfold errAR errP
  have h90 : 0 ≤ 9 * x := by linarith
  have hO := dS_nonneg ht j d L .oracle h90
  have hA := dS_nonneg ht j d L .alice h90
  have hB := dS_nonneg ht j d L .bob h90
  positivity

/-- **The error is at least the typed failure.** -/
theorem le_errAR {x : ℝ} (hx : 0 ≤ x) : x ≤ errAR t ht j d L x := by
  unfold errAR errP
  have h90 : 0 ≤ 9 * x := by linarith
  have hO := dS_nonneg ht j d L .oracle h90
  have hA := dS_nonneg ht j d L .alice h90
  have hB := dS_nonneg ht j d L .bob h90
  have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hq : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht) := by positivity
  nlinarith

theorem errAR_pos (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 0 < errAR t ht j d L x := by
  unfold errAR errP
  have h90 : 0 ≤ 9 * x := by linarith
  have hO := dS_nonneg ht j d L .oracle h90
  have hA := dS_nonneg ht j d L .alice h90
  have hB := dS_nonneg ht j d L .bob h90
  have hq : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

end Error

/-! ## The oracularized input -/

section Input

variable {ℓV : ℕ} (V : TailoredVerifier ℓV) (n : ℕ)

theorem roleFamily_liftedCl_eval (r : Role) (z : V.Questions n) :
    (roleFamily (liftedCl V n) r).eval z = oq V n r z := by
  cases r
  · exact CLFun.eval_ident _ _
  · exact CLFun.eval_liftTo _ _ (Nat.le_succ ℓV) _ _
  · exact CLFun.eval_liftTo _ _ (Nat.le_succ ℓV) _ _

/-- **The oracularized input's game is the input's.** -/
theorem inCL_toGame : (inCL V n).toGame = (V.tgame n).toGame := by
  have hA : (liftedCl V n .alice).eval = (V.sampler.cl n .alice).eval :=
    funext fun z => CLFun.eval_liftTo _ _ (Nat.le_succ ℓV) _ _
  have hB : (liftedCl V n .bob).eval = (V.sampler.cl n .bob).eval :=
    funext fun z => CLFun.eval_liftTo _ _ (Nat.le_succ ℓV) _ _
  have e : inCL V n = inSeeded V n := by
    simp only [inCL, SeededGame.ofCL, hA, hB]
    rfl
  rw [e]
  rfl

end Input

/-! ## The decoded strategy's failure -/

section Failure

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}
  (T : M.ProjStrat (arGame d hM sel L hLM V n Cc hm P B)) (hL : LIDT.Simul.SoundIn M)
  (hd : 1 ≤ d)

/-- **The decoded strategy's failure at a seed**, over the nine ordered pairs of roles. -/
theorem sum_roles_condFail_le (z : V.Questions n) :
    ∑ u : Role, ∑ v : Role, M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd)
        (u, oq V n u z) (v, oq V n v z)
      ≤ 3 * gcA T hL hd z + 3 * gcB T hL hd z
        + M.dis (GA T hL hd .oracle z) (GB T hL hd .oracle z)
        + M.dis (GA T hL hd .alice (oq V n .alice z)) (GB T hL hd .alice (oq V n .alice z))
        + M.dis (GA T hL hd .bob (oq V n .bob z)) (GB T hL hd .bob (oq V n .bob z))
        + (M.dis ((GA T hL hd .oracle z).map (restr L .alice))
            (GB T hL hd .alice (oq V n .alice z))
          + M.dis ((GA T hL hd .oracle z).map (restr L .bob)) (GB T hL hd .bob (oq V n .bob z))
          + M.dis (GA T hL hd .alice (oq V n .alice z))
            ((GB T hL hd .oracle z).map (restr L .alice))
          + M.dis (GA T hL hd .bob (oq V n .bob z))
            ((GB T hL hd .oracle z).map (restr L .bob))) := by
  simp only [Role.sum_eq]
  rw [show oq V n .oracle z = z from rfl]
  have h1 := condFail_OO_le T hL hd z
  have h2 := condFail_Or_le T hL hd (r := .alice) (by decide) z
  have h3 := condFail_Or_le T hL hd (r := .bob) (by decide) z
  have h4 := condFail_rO_le T hL hd (r := .alice) (by decide) z
  have h5 := condFail_rO_le T hL hd (r := .bob) (by decide) z
  have h6 := condFail_rr_le T hL hd (r := .alice) (by decide) (oq V n .alice z)
  have h7 := condFail_rr_le T hL hd (r := .bob) (by decide) (oq V n .bob z)
  have h8 := condFail_rr'_le T hL hd (r := .alice) (r' := .bob) (by decide) (by decide)
    (by decide) (oq V n .alice z) (oq V n .bob z)
  have h9 := condFail_rr'_le T hL hd (r := .bob) (r' := .alice) (by decide) (by decide)
    (by decide) (oq V n .bob z) (oq V n .alice z)
  have hg0 : 0 ≤ gcA T hL hd z := Finset.sum_nonneg fun f _ => by
    split_ifs
    · exact le_refl 0
    · exact M.bornProb_nonneg ((GA T hL hd .oracle z).op_nonneg f) zero_le_one
  have hg1 : 0 ≤ gcB T hL hd z := Finset.sum_nonneg fun f _ => by
    split_ifs
    · exact le_refl 0
    · exact M.bornProb_nonneg zero_le_one ((GB T hL hd .oracle z).op_nonneg f)
  linarith

open Classical in
/-- **The decoded strategy fails the typed oracularized game at most `errAR` of the typed
failure**, once the field has `2 (M + 1) d` and `2 m (5 + 6(d + 1))` elements. -/
theorem one_sub_value_decoded_le {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ}
    (H : HonestHyp L V n prm Cc Tt) (hP : ArSampler hM sel V n P)
    (hq : 2 * ((2 ^ j + 1) * d) ≤ Fintype.card (Fq t ht))
    (hτ : 2 * (L.m * chkDeg 5 d) ≤ Fintype.card (Fq t ht)) :
    1 - (decoded T hL hd).value ≤ errAR t ht j d L (1 - T.value) := by
  set θ := 1 - T.value with hθ
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (BipartiteModel.ProjStrat.value_le_one _)
  set Zc : ℝ := (Fintype.card (V.Questions n) : ℝ) with hZc
  have hZ0 : 0 < Zc := by positivity
  -- the failure, by seeds and roles
  have hT := MIPRE.AnswerReduction.one_sub_povmValue_typed M (liftedCl V n) (inCL V n).oaccepts
    (MAd T hL hd) (MBd T hL hd)
  have hroles : ∀ z u v, M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd)
      (u, (roleFamily (liftedCl V n) u).eval z) (v, (roleFamily (liftedCl V n) v).eval z) =
      M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd) (u, oq V n u z) (v, oq V n v z) :=
    fun z u v => by rw [roleFamily_liftedCl_eval, roleFamily_liftedCl_eval]
  -- the summed bounds, in the form `sum_roles_condFail_le` produces
  have hBG : ∑ z, ∑ f, (if Good j L hLM f then 0
      else M.bornProb ((GA T hL hd .oracle z).op f) 1)
      ≤ Zc * (2 * 2 ^ j * (12 * dS t ht j d L .oracle (9 * θ) + 1782 * θ)) :=
    sum_badGood_le T hL hd hP hq
  have hBD : ∑ z, ∑ f, (if Dense L hLM (circOf L V n Cc hm z) f then 0
      else M.bornProb ((GA T hL hd .oracle z).op f) 1)
      ≤ Zc * (2 * dS t ht j d L .oracle (9 * θ) + 162 * θ) :=
    sum_badDense_le T hL hd hP hτ
  have hOO : ∑ z, M.dis (GA T hL hd .oracle z) (GB T hL hd .oracle z)
      ≤ Zc * dS t ht j d L .oracle (9 * θ) :=
    sum_dis_GA_GB_le T hL hd hP .oracle
  have hAA := sum_dis_GA_GB_le T hL hd hP .alice
  have hBB := sum_dis_GA_GB_le T hL hd hP .bob
  have hPA' : ∑ z, M.dis ((GA T hL hd .oracle z).map (restr L .alice))
      (GB T hL hd .alice (oq V n .alice z)) ≤ Zc * errP t ht j d L .alice θ :=
    sum_dis_GAO_GBr_poly_le T hL hd hP (r := .alice) (by decide)
  have hPB' : ∑ z, M.dis ((GA T hL hd .oracle z).map (restr L .bob))
      (GB T hL hd .bob (oq V n .bob z)) ≤ Zc * errP t ht j d L .bob θ :=
    sum_dis_GAO_GBr_poly_le T hL hd hP (r := .bob) (by decide)
  have hPA : ∑ z, M.dis (GA T hL hd .alice (oq V n .alice z))
      ((GB T hL hd .oracle z).map (restr L .alice)) ≤ Zc * errP t ht j d L .alice θ :=
    sum_dis_GAr_GBO_poly_le T hL hd hP (r := .alice) (by decide)
  have hPB : ∑ z, M.dis (GA T hL hd .bob (oq V n .bob z))
      ((GB T hL hd .oracle z).map (restr L .bob)) ≤ Zc * errP t ht j d L .bob θ :=
    sum_dis_GAr_GBO_poly_le T hL hd hP (r := .bob) (by decide)
  have hgA : ∑ z, gcA T hL hd z ≤ ∑ z, ∑ f, (if Good j L hLM f then 0
        else M.bornProb ((GA T hL hd .oracle z).op f) 1)
      + ∑ z, ∑ f, (if Dense L hLM (circOf L V n Cc hm z) f then 0
        else M.bornProb ((GA T hL hd .oracle z).op f) 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => gcA_le T hL hd H z
  have hgB : ∑ z, gcB T hL hd z ≤ ∑ z, M.dis (GA T hL hd .oracle z) (GB T hL hd .oracle z)
      + (∑ z, ∑ f, (if Good j L hLM f then 0
        else M.bornProb ((GA T hL hd .oracle z).op f) 1)
      + ∑ z, ∑ f, (if Dense L hLM (circOf L V n Cc hm z) f then 0
        else M.bornProb ((GA T hL hd .oracle z).op f) 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => gcB_le T hL hd H z
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ univ) => sum_roles_condFail_le T hL hd z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  -- the failure
  change 1 - M.povmValue (oGameT V n) (MAd T hL hd) (MBd T hL hd) ≤ _
  rw [hT]
  simp only [hroles]
  have hcard : ((Fintype.card (Fin (V.sampler.dim n) → CL.𝔽₂) : ℕ) : ℝ) = Zc := rfl
  rw [hcard]
  have hO0 := dS_nonneg ht j d L .oracle (by linarith : 0 ≤ 9 * θ)
  have hE0 := errAR_nonneg (t := t) (ht := ht) (j := j) (d := d) (L := L) hθ0
  have htot : ∑ z, ∑ u : Role, ∑ v : Role, M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd)
      (u, oq V n u z) (v, oq V n v z) ≤ Zc * errAR t ht j d L θ := by
    refine hsum.trans ?_
    unfold errAR
    nlinarith
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

end Failure

/-! ## The soundness of the answer-reduced game -/

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}

/-- An answer as one of the bounded answers, when its length allows. -/
def decB (B : ℕ) (a : Cost.BitStr) : Verifier.Answers B :=
  if h : a.length ≤ B then ⟨a, h⟩ else ⟨[], Nat.zero_le B⟩

open Classical in
/-- **The presented game's value is at most the detyped game's.** -/
theorem valStar_presented_ar_le (hB : ∀ u, len t j d L u ≤ B) :
    (presented arGraph (CL.Detyping.game arGraph P (arDt d hM sel L hLM V n Cc hm B))
        (tdata t ht j d L (V.sampler.dim n) sel hLM (circOf L V n Cc hm))).valStar
      ≤ quantumValue (CL.Detyping.game arGraph P (arDt d hM sel L hLM V n Cc hm B)) :=
  valStar_presented_le arGraph _ (arDt d hM sel L hLM V n Cc hm B) (fun _ _ _ _ => rfl) _
    (fun _ => decB B) ⟨[], Nat.zero_le B⟩ fun u v a b _ hab => by
      have h := (accepts_iff t ht j d L _ sel hLM _ u v a b).1 hab
      have ha : a.length ≤ B := h.1 ▸ hB u.1
      have hb : b.length ≤ B := h.2.1 ▸ hB v.1
      have e1 : (decB B a).1 = a := by simp [decB, ha]
      have e2 : (decB B b).1 = b := by simp [decB, hb]
      unfold arDt
      rw [e1, e2]
      exact decide_eq_true hab

/-- **The soundness of the answer-reduced game** (prop:completeness_soundness_combi_ans_red,
item 2): if the game presented by the typed data on an answer-reduced sampler has
`val* > 1 - ε`, then `val*(𝒱_n) ≥ 1 - 24 √(errAR (16⁹ ε))`, once the field has `2 (M + 1) d` and
`2 m (5 + 6(d + 1))` elements. -/
theorem valStar_ar_sound {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ}
    (H : HonestHyp L V n prm Cc Tt) (hd : 1 ≤ d) (hP : ArSampler hM sel V n P) (hℓ : 0 < ℓ)
    (hB : ∀ u, len t j d L u ≤ B) (hq : 2 * ((2 ^ j + 1) * d) ≤ Fintype.card (Fq t ht))
    (hτ : 2 * (L.m * chkDeg 5 d) ≤ Fintype.card (Fq t ht)) {ε : ℝ} (hε : 0 < ε)
    (h : 1 - ε < (presented arGraph (CL.Detyping.game arGraph P (arDt d hM sel L hLM V n Cc hm B))
      (tdata t ht j d L (V.sampler.dim n) sel hLM (circOf L V n Cc hm))).valStar) :
    1 - 24 * √(errAR t ht j d L (16 ^ 9 * ε)) ≤ V.valStar n := by
  have hv0 : 0 ≤ V.valStar n := quantumValue_nonneg _
  have hε9 : 0 ≤ 16 ^ 9 * ε := by positivity
  -- the trivial case
  by_cases hbig : 1 ≤ 16 ^ 9 * ε
  · have h1 : 1 ≤ errAR t ht j d L (16 ^ 9 * ε) := hbig.trans (le_errAR hε9)
    have h2 : 1 ≤ √(errAR t ht j d L (16 ^ 9 * ε)) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt h1
    linarith
  push Not at hbig
  -- the detyped game, then the typed game
  have h1 : 1 - ε < quantumValue (CL.Detyping.game arGraph P (arDt d hM sel L hLM V n Cc hm B)) :=
    lt_of_lt_of_le h (valStar_presented_ar_le hB)
  have h2 := CL.Detyping.quantumValue_typedGame_ge arGraph arGraph_symm arGraph_nonempty P
    hP.exactlyOn hℓ (arDt d hM sel L hLM V n Cc hm B)
  rw [show Fintype.card (Role × LIDT.CL.Ty) = 9 from rfl] at h2
  have h3 : 1 - 16 ^ 9 * ε < quantumValue (arGame d hM sel L hLM V n Cc hm P B) := by
    have : (16 : ℝ) ^ 9 * (1 - quantumValue
        (CL.Detyping.game arGraph P (arDt d hM sel L hLM V n Cc hm B))) < 16 ^ 9 * ε :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    exact lt_of_lt_of_le (by linarith) h2
  -- a strategy of a tensor-product model in which the seeded test is sound
  obtain ⟨𝒞, 𝒜, ℬ, _, _, _, _, _, _, _, _, _, _, _, _, _, M, hSound, hdom, T, hT⟩ :=
    LIDT.Simul.approxSoundIn_tensor (arGame d hM sel L hLM V n Cc hm P B)
      (by linarith : (0 : ℝ) ≤ 1 - 16 ^ 9 * ε) (by rwa [ValueModel.tensor_val])
  have hθ0 : 0 ≤ 1 - T.value := sub_nonneg.mpr (BipartiteModel.ProjStrat.value_le_one _)
  have hθ : 1 - T.value < 16 ^ 9 * ε := by linarith
  -- the decoded strategy, then oracularization
  have hdec := one_sub_value_decoded_le T hSound hd H hP hq hτ
  have hdv := hdom (oGameT V n) (decoded T hSound hd)
  have hor := SeededGame.val_typedGame_le ValueModel.tensor_oracularSound (liftedCl V n)
    (V.tgame n).toGame.D (inCL V n).oaccepts (fun _ a => a) (fun _ _ _ _ hab => hab)
  have hlt := errAR_lt (t := t) (ht := ht) (j := j) (d := d) (L := L) hθ0 hθ
  have hor2 : 1 - errAR t ht j d L (16 ^ 9 * ε) <
      ValueModel.tensor.val (inCL V n).oracular.toGame := by
    have : (decoded T hSound hd).value ≤ ValueModel.tensor.val (inCL V n).oracular.toGame :=
      hdv.trans hor
    linarith
  have hfin := ValueModel.tensor_oracularSound.oracular (inCL V n)
    (errAR_pos hd hε9) hor2
  rw [ValueModel.tensor_val, inCL_toGame] at hfin
  exact hfin

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.Meets -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The output verifier of the answer reduction, from its specification

Slice P4h of `planning/aldous-lyons-track.md`, its semantic half. The output tailored verifier of
the answer reduction at an index `n` *meets* the answer-reduced game presented by the typed data
`tdata` on the typed game of an answer-reduced sampler (`ArMeets`) when its sampler's distribution
is the presented game's weights along an equivalence of the questions, and its two programs
output the presented lengths and constraints (`TailoredVerifier.MeetsAt`). Then its `n`-th game
extends the presented one, and the two clauses of prop:completeness_soundness_combi_ans_red
(II:10487) carry over to it:

* `hasPerfectZPC_of_arMeets`: completeness, from `hasPerfectZPC_ar` (P4d);
* `valStar_sound_of_arMeets`: soundness, from `valStar_ar_sound` (P4e).

What remains for the contract is the output's programs and the proof that they meet the
presented game (P4h's programs), and the parameters under which the hypotheses hold (P4i).
-/

namespace MIPRE.Tailored.AnsRed.Typed

open Cost MIPRE.CL MIPRE.SAT

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}
  {ℓW : ℕ} {W : TailoredVerifier ℓW}

variable (d hM sel L hLM V n Cc hm P B) in
/-- **The answer-reduced game presented by the typed data**, on the typed game of the CL
functions `P`, with answers bounded by `B`. -/
noncomputable abbrev arPresented :
    TailoredGame (Detyping.Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n + D j * t)) → ZMod 2) :=
  presented arGraph (CL.Detyping.game arGraph P (arDt d hM sel L hLM V n Cc hm B))
    (tdata t ht j d L (V.sampler.dim n) sel hLM (circOf L V n Cc hm))

variable (d hM sel L hLM V n Cc hm P B W) in
/-- **The output verifier `W` meets the presented answer-reduced game at `n`** along `e`. -/
abbrev ArMeets (e : (Detyping.Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n + D j * t)) →
    ZMod 2) ≃ W.Questions n) : Prop :=
  W.MeetsAt n (arPresented d hM sel L hLM V n Cc hm P B) e

/-- **Completeness of the output verifier**: a perfect ZPC strategy of the input's `n`-th game
gives one of the output's, for a degree `d ≥ 17`, an answer bound at least the types' lengths,
and circuits under which the honest PCPs of accepted answers satisfy the checks. -/
theorem hasPerfectZPC_of_arMeets {e : (Detyping.Coord (Role × LIDT.CL.Ty)
      (Fin (V.sampler.dim n + D j * t)) → ZMod 2) ≃ W.Questions n}
    (h : ArMeets d hM sel L hLM V n Cc hm P B W e) {prm : PolyTimeFun ℕ (Unary × Unary)}
    {Tt : ℕ} (H : HonestHyp L V n prm Cc Tt) (hd : 17 ≤ d) (hP : ArSampler hM sel V n P)
    (hℓ : 0 < ℓ) (hB : ∀ u, len t j d L u ≤ B) (hV : V.HasPerfectZPC n) : W.HasPerfectZPC n :=
  h.hasPerfectZPC (hasPerfectZPC_ar d hM sel L hLM V n Cc hm P H hd hP hℓ hB hV)

/-- **Soundness of the output verifier**: if the output's `n`-th game has `val* > 1 - ε`, then
`val*(𝒱_n) ≥ 1 - 24 √(errAR (16⁹ ε))`, once the field has `2 (M + 1) d` and
`2 m (5 + 6(d + 1))` elements. -/
theorem valStar_sound_of_arMeets {e : (Detyping.Coord (Role × LIDT.CL.Ty)
      (Fin (V.sampler.dim n + D j * t)) → ZMod 2) ≃ W.Questions n}
    (h : ArMeets d hM sel L hLM V n Cc hm P B W e) {prm : PolyTimeFun ℕ (Unary × Unary)}
    {Tt : ℕ} (H : HonestHyp L V n prm Cc Tt) (hd : 1 ≤ d) (hP : ArSampler hM sel V n P)
    (hℓ : 0 < ℓ) (hB : ∀ u, len t j d L u ≤ B)
    (hq : 2 * ((2 ^ j + 1) * d) ≤ Fintype.card (Fq t ht))
    (hτ : 2 * (L.m * chkDeg 5 d) ≤ Fintype.card (Fq t ht)) {ε : ℝ} (hε : 0 < ε)
    (hv : 1 - ε < W.valStar n) :
    1 - 24 * √(errAR t ht j d L (16 ^ 9 * ε)) ≤ V.valStar n :=
  valStar_ar_sound H hd hP hℓ hB hq hτ hε (by rwa [← h.valStar_eq])

end MIPRE.Tailored.AnsRed.Typed

end

/- MIPRE.Background.Tailored.AnswerReduction.OutSampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The answer-reduced sampler

Slice P4h of `planning/aldous-lyons-track.md`: the sampler of the output tailored verifier of the
answer reduction, as the contract `TailoredAnswerReduction` asks for it, a function of the input
sampler and the parameters `(λ, μ, σ)` whose program is computed from the input sampler's in
polynomial time (`arSamplerProg_eq`).

* `arTyped`: the typed sampler, the oracularized input sampler (`oracleSampler`) and the
  low-degree half (`LdFamily.directSampler`) side by side (`TypedSampler.prodDirect`); its CL
  functions are the answer-reduced family `arCl` (`arTyped_cl`), an answer-reduced sampler
  (`arSampler_arCl`).
* `arSampler`: the typed sampler detyped along the complete graph with loops
  (`CL.Detyping.sampler`), of level `max (ℓ + 1) 3 + 2`.
* `arSampler_dist`: its question distribution, read along the numbering of the detyped
  coordinates (`vectorEquiv`), is the detyped game's, which the presented answer-reduced game
  takes (`dist_arPresented`): the sampler half of `TailoredVerifier.MeetsAt`.

The parameters of the low-degree half come from a routine (`LdRoutine`), fixed with the rest of
the parameters in P4i.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.CL.CLFun MIPRE.SAT

/-- **A parameter routine for the low-degree half**: the families of parameters at each
`(λ, μ, σ)`, and a polynomial-time map from `(λ, μ, σ)` to a closed program computing them at each
index. -/
structure LdRoutine where
  /-- The parameters of the low-degree half at `(λ, μ, σ)`. -/
  fam : ℕ → ℕ → ℕ → LdFamily
  /-- The parameter program, from `(λ, μ, σ)`. -/
  parPF : PolyTimeFun (ℕ × ℕ × ℕ) Prog
  closed : ∀ lam mu sigma, (parPF (lam, mu, sigma)).WellScoped 1
  runs : ∀ lam mu sigma n, ∃ t, (parPF (lam, mu, sigma)).Runs (encode n)
    ((fam lam mu sigma).pd n) t

namespace LdRoutine

variable (R : LdRoutine) (lam mu sigma : ℕ)

/-- The low-degree half at `(λ, μ, σ)`, directly answered. -/
def ldDirect : DirectSampler 3 LIDT.CL.Ty :=
  (R.fam lam mu sigma).directSampler (R.parPF (lam, mu, sigma)) (R.closed lam mu sigma)
    (R.runs lam mu sigma)

/-- **The answer-reduced typed sampler**: the oracularized input sampler and the low-degree half,
side by side. -/
def arTyped {ℓ : ℕ} (S : CL.Sampler (ℓ + 1)) :
    TypedSampler (max (ℓ + 1) 3) (Role × LIDT.CL.Ty) :=
  TypedSampler.prodDirect (oracleSampler S) (R.ldDirect lam mu sigma) (max (ℓ + 1) 3) (by omega)
    (le_max_left _ _) (le_max_right _ _)

/-- **The typed sampler's CL functions are the answer-reduced family.** -/
theorem arTyped_cl {ℓ : ℕ} (V : TailoredVerifier (ℓ + 1)) (n : ℕ) (w : Player)
    (u : Role × LIDT.CL.Ty) :
    (R.arTyped lam mu sigma V.sampler).cl n w u = arCl ((R.fam lam mu sigma).sel n) n V u := rfl

theorem arTyped_dim {ℓ : ℕ} (S : CL.Sampler (ℓ + 1)) (n : ℕ) :
    (R.arTyped lam mu sigma S).dim n =
      S.dim n + D ((R.fam lam mu sigma).j n) * (R.fam lam mu sigma).t n := rfl

/-- **The answer-reduced sampler**: the typed sampler detyped along the complete graph with
loops. -/
def arSampler {ℓ : ℕ} (S : CL.Sampler (ℓ + 1)) : CL.Sampler (max (ℓ + 1) 3 + 2) :=
  CL.Detyping.sampler arGraph (R.arTyped lam mu sigma S) (by omega)

/-- The detyped questions, numbered, as the answer-reduced sampler's questions. -/
abbrev qe {ℓ : ℕ} (S : CL.Sampler (ℓ + 1)) (n : ℕ) :
    (Detyping.Coord (Role × LIDT.CL.Ty) (Fin ((R.arTyped lam mu sigma S).dim n)) → 𝔽₂) ≃
      (Fin ((R.arSampler lam mu sigma S).dim n) → 𝔽₂) :=
  CL.Detyping.DeciderProgram.vectorEquiv ((R.arTyped lam mu sigma S).dim n)

/-- **The question distribution of the answer-reduced sampler** is the detyped game's, read
along the numbering. -/
theorem arSampler_dist {ℓ : ℕ} (V : TailoredVerifier (ℓ + 1)) (n : ℕ) {A B : Type*}
    [Fintype A] [Fintype B]
    (Dt : Detyping.Question (Role × LIDT.CL.Ty) (Fin ((R.arTyped lam mu sigma V.sampler).dim n)) →
      Detyping.Question (Role × LIDT.CL.Ty) (Fin ((R.arTyped lam mu sigma V.sampler).dim n)) →
        A → B → Bool)
    (x y : Detyping.Coord (Role × LIDT.CL.Ty) (Fin ((R.arTyped lam mu sigma V.sampler).dim n)) →
      𝔽₂) :
    (R.arSampler lam mu sigma V.sampler).dist n (R.qe lam mu sigma V.sampler n x)
        (R.qe lam mu sigma V.sampler n y) =
      (CL.Detyping.game arGraph (fun _ u => arCl ((R.fam lam mu sigma).sel n) n V u) Dt).μ x y :=
  (CL.Detyping.DeciderProgram.numbered_clDist arGraph (R.arTyped lam mu sigma V.sampler) n x
    y).trans (CL.Detyping.game_mu_eq_clDist arGraph _ Dt x y).symm

/-! ## The program -/

/-- The typed sampler's program, from the input sampler's and `(λ, μ, σ)`. -/
def typedPF (ℓ : ℕ) : PolyTimeFun (Prog × ℕ × ℕ × ℕ) Prog :=
  (PolyTimeFun.smn (Prog × ℕ × Prog)).comp
    ((const (ProductSampler.core ldAnswerProg ldDimProg)).pair
      ((OracleSampler.samplerProgFun.comp fst).pair ((const (ℓ + 1)).pair (R.parPF.comp snd))))

/-- **The answer-reduced sampler's program**, from the input sampler's and `(λ, μ, σ)`. -/
def arSamplerProg (ℓ : ℕ) : PolyTimeFun (Prog × ℕ × ℕ × ℕ) Prog :=
  (ProgBuild.routeOneCallF (CL.Detyping.Program.route arGraph)
    (CL.Detyping.Program.post (CL.Detyping.graphDim (Role × LIDT.CL.Ty)))).comp (R.typedPF ℓ)

theorem arSamplerProg_eq {ℓ : ℕ} (S : CL.Sampler (ℓ + 1)) :
    R.arSamplerProg ℓ (S.prog, lam, mu, sigma) = (R.arSampler lam mu sigma S).prog := rfl

end LdRoutine

/-! ## The presented game's weights -/

variable {d : ℕ} (R : LdRoutine) (lam mu sigma : ℕ) {ℓ : ℕ} {V : TailoredVerifier (ℓ + 1)}
  {n : ℕ} {L : PcpDims} {hLM : L.m ≤ 2 ^ (R.fam lam mu sigma).j n}
  {Cc : V.Questions n → Circuit} {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {B : ℕ}

/-- **The answer-reduced sampler's distribution is the presented game's weights**, along the
numbering of the detyped questions. -/
theorem dist_arPresented
    (x y : Detyping.Coord (Role × LIDT.CL.Ty) (Fin ((R.arTyped lam mu sigma V.sampler).dim n)) →
      𝔽₂) :
    (R.arSampler lam mu sigma V.sampler).dist n (R.qe lam mu sigma V.sampler n x)
        (R.qe lam mu sigma V.sampler n y) =
      (arPresented d ((R.fam lam mu sigma).dvd n) ((R.fam lam mu sigma).sel n) L hLM V n Cc hm
        (fun _ u => arCl ((R.fam lam mu sigma).sel n) n V u) B).μ x y :=
  R.arSampler_dist lam mu sigma V n
    (arDt d ((R.fam lam mu sigma).dvd n) ((R.fam lam mu sigma).sel n) L hLM V n Cc hm B) x y

end MIPRE.Tailored.AnsRed.Typed

end
end


