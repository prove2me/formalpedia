-- Prove2me | Definitions.hex_83.hex_49.Def_NCTBatch180
-- name    : NCTBatch180
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:41:55.260165+00:00
-- url     : https://prove2.me/theorems/8349ebcb-086c-5c95-a8c6-d45654beba84
-- title:
--   Coordinate layout and sampler for the reduced verifier
-- statement:
--   The proof slots determine the query layout. A binary conditionally linear family implements the sampler of the reduced verifier with the specified typed questions.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/AnswerReduction/SoundIsolate.lean
--   Companion modules in the same revision include MIPRE.Background.AnswerReduction.Layout, MIPRE.Background.AnswerReduction.Family, MIPRE.Background.Tailored.AnswerReduction.Typed, MIPRE.Background.AnswerReduction.TypedGame.

import Mathlib.Data.List.GetD
import Definitions.hex_e7.hex_a0.Def_NCTBatch095
import Definitions.hex_a6.hex_09.Def_NCTBatch045
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_ea.hex_fd.Def_NCTBatch168
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_94.hex_2d.Def_NCTBatch125
import Definitions.hex_de.hex_d8.Def_NCTBatch148
import Definitions.hex_70.hex_33.Def_NCTBatch181
import Definitions.hex_a1.hex_e4.Def_NCTBatch052
import Definitions.hex_ac.hex_a4.Def_NCTBatch126
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_53.hex_73.Def_NCTBatch141
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_37.hex_6d.Def_NCTBatch090

/- MIPRE.Background.AnswerReduction.Layout -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The layout of the PCP coordinates

Piece AR-3d of `planning/answer-reduction.md`: how a program reads a vector of `V^pcp`.

* The coordinates are numbered in three runs (`coordIndex`): the concatenated point register
  `V_{6,pt}` (`pt6`, `m'` coordinates), the concatenated direction register `V_{6,dir}` (`dir6`),
  and the six seeds. A vector of `V^pcp` is thus the three lists `ptOf6`, `dirOf6`, `seedsOf`.
* Each copy of the test is a contiguous run of `V_{6,pt}` and of `V_{6,dir}` with its own seed
  (`regsAt`): copy `i ≤ 5` at offset `i·m` and length `m` (`regs_eq`), copy `6` at offset `0` and
  length `m'` (`regs6_eq`).
* The bits of the downsized vector, numbered by `bitIndex`, are the field elements' Shoup bits in
  that order (`toBits_pcp`), so a program reads them by cutting `k`-bit blocks.
-/

noncomputable section

namespace MIPRE.AnswerReduction.Pcp

open Finset MIPRE.LIDT MIPRE.LIDT.CL SAT MIPRE.CL Cost

variable (P : PcpParams)

/-! ## The concatenated registers -/

theorem dir6_block (i : Fin 5) (j : Fin P.m) :
    dir6 P ⟨i * P.m + j, by
      have h1 : (i : ℕ) * P.m ≤ 4 * P.m := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp i.isLt)
      have h2 : (j : ℕ) < P.m := j.isLt
      simp only [PcpParams.m']
      omega⟩ = .dir i j := by
  have hj : (j : ℕ) < P.m := j.isLt
  have hi : (i : ℕ) < 5 := i.isLt
  have hlt : (i : ℕ) * P.m + j < 5 * P.m := by nlinarith
  have hm : 0 < P.m := by omega
  simp only [dir6, dif_pos hlt]
  congr 1
  · apply Fin.ext
    simp only
    rw [show (i : ℕ) * P.m + j = j + P.m * i by ring, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hj, zero_add]
  · apply Fin.ext
    simp only
    rw [show (i : ℕ) * P.m + j = j + P.m * i by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj]

theorem pt6_aux (j : Fin (5 + P.s)) :
    pt6 P ⟨5 * P.m + j, by have := j.isLt; simp only [PcpParams.m']; omega⟩ = .auxPt j := by
  simp only [pt6, show ¬ (5 * P.m + (j : ℕ) < 5 * P.m) by omega, dif_neg, not_false_eq_true]
  congr 1
  exact Fin.ext (by simp)

theorem dir6_aux (j : Fin (5 + P.s)) :
    dir6 P ⟨5 * P.m + j, by have := j.isLt; simp only [PcpParams.m']; omega⟩ = .auxDir j := by
  simp only [dir6, show ¬ (5 * P.m + (j : ℕ) < 5 * P.m) by omega, dif_neg, not_false_eq_true]
  congr 1
  exact Fin.ext (by simp)

theorem pt6_ne_coord (r : Fin P.m') (c : Fin 6) : pt6 P r ≠ .coord c := by
  unfold pt6; split_ifs <;> simp

theorem dir6_ne_coord (r : Fin P.m') (c : Fin 6) : dir6 P r ≠ .coord c := by
  unfold dir6; split_ifs <;> simp

/-! ## A copy of the test as a run of the concatenated registers -/

/-- The registers of a copy at offset `o` and length `sz` of the concatenated registers, with
the seed `c`. -/
def regsAt (o sz : ℕ) (c : Fin 6) (h : o + sz ≤ P.m') : Regs (Coord P) sz where
  pt j := pt6 P ⟨o + j, by omega⟩
  dir j := dir6 P ⟨o + j, by omega⟩
  coord := .coord c
  pt_injective a b hab := by
    have := pt6_injective P hab
    exact Fin.ext (by simpa using this)
  dir_injective a b hab := by
    have := dir6_injective P hab
    exact Fin.ext (by simpa using this)
  pt_ne_dir _ _ hab := (regs6 P).pt_ne_dir _ _ hab
  pt_ne_coord _ := pt6_ne_coord P _ c
  dir_ne_coord _ := dir6_ne_coord P _ c

theorem regs_le (i : Fin 5) : (i : ℕ) * P.m + P.m ≤ P.m' := by
  have := i.isLt
  have : (i : ℕ) * P.m + P.m ≤ 5 * P.m := by nlinarith
  simp only [PcpParams.m']
  omega

theorem regs_eq (i : Fin 5) : regs P i = regsAt P (i * P.m) P.m i.castSucc (regs_le P i) := by
  unfold regs regsAt
  congr 1
  · funext j; exact (pt6_block P i j).symm
  · funext j; exact (dir6_block P i j).symm

theorem regs6_eq : regs6 P = regsAt P 0 P.m' 5 (by simp) := by
  simp only [regs6, regsAt, Regs.mk.injEq, zero_add]

/-! ## The three runs -/

variable {F : Type*}

/-- The concatenated point register of a vector. -/
def ptOf6 (x : Coord P → F) : Fin P.m' → F := fun r => x (pt6 P r)

/-- The concatenated direction register of a vector. -/
def dirOf6 (x : Coord P → F) : Fin P.m' → F := fun r => x (dir6 P r)

/-- The six seeds of a vector. -/
def seedsOf (x : Coord P → F) : Fin 6 → F := fun c => x (.coord c)

/-- The three runs of the coordinates. -/
def layout : Coord P ≃ Fin P.m' ⊕ Fin P.m' ⊕ Fin 6 where
  toFun
    | .pt i j => .inl ⟨i * P.m + j, by have := regs_le P i; have := j.isLt; omega⟩
    | .dir i j => .inr (.inl ⟨i * P.m + j, by have := regs_le P i; have := j.isLt; omega⟩)
    | .coord c => .inr (.inr c)
    | .auxPt j => .inl ⟨5 * P.m + j, by have := j.isLt; simp only [PcpParams.m']; omega⟩
    | .auxDir j => .inr (.inl ⟨5 * P.m + j, by have := j.isLt; simp only [PcpParams.m']; omega⟩)
  invFun
    | .inl r => pt6 P r
    | .inr (.inl r) => dir6 P r
    | .inr (.inr c) => .coord c
  left_inv c := by
    cases c with
    | pt i j => exact pt6_block P i j
    | dir i j => exact dir6_block P i j
    | coord c => rfl
    | auxPt j => exact pt6_aux P j
    | auxDir j => exact dir6_aux P j
  right_inv c := by
    rcases c with r | r | c
    · simp only [pt6]
      split_ifs with h
      · simp only [Sum.inl.injEq]
        exact Fin.ext (by simp only; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _)
      · simp only [Sum.inl.injEq]
        exact Fin.ext (by simp only; omega)
    · simp only [dir6]
      split_ifs with h
      · simp only [Sum.inr.injEq, Sum.inl.injEq]
        exact Fin.ext (by simp only; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _)
      · simp only [Sum.inr.injEq, Sum.inl.injEq]
        exact Fin.ext (by simp only; omega)
    · rfl

/-- The number of coordinates of `V^pcp`, in the three runs. -/
abbrev pcpDim : ℕ := P.m' + (P.m' + 6)

theorem pcpDim_eq : pcpDim P = 10 * P.m + 2 * P.s + 16 := by
  simp only [pcpDim, PcpParams.m']; ring

/-- The numbering of the coordinates: `V_{6,pt}`, then `V_{6,dir}`, then the seeds. -/
def coordIndex : Coord P ≃ Fin (pcpDim P) :=
  (layout P).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

theorem layout_pt6 (r : Fin P.m') : layout P (pt6 P r) = .inl r :=
  (layout P).apply_symm_apply (.inl r)

theorem layout_dir6 (r : Fin P.m') : layout P (dir6 P r) = .inr (.inl r) :=
  (layout P).apply_symm_apply (.inr (.inl r))

theorem layout_coord (c : Fin 6) : layout P (.coord c) = .inr (.inr c) := rfl

@[simp] theorem coordIndex_symm_castAdd (r : Fin P.m') :
    (coordIndex P).symm (Fin.castAdd (P.m' + 6) r) = pt6 P r := by
  rw [Equiv.symm_apply_eq]
  simp [coordIndex, layout_pt6]

@[simp] theorem coordIndex_symm_natAdd_castAdd (r : Fin P.m') :
    (coordIndex P).symm (Fin.natAdd P.m' (Fin.castAdd 6 r)) = dir6 P r := by
  rw [Equiv.symm_apply_eq]
  simp [coordIndex, layout_dir6]

@[simp] theorem coordIndex_symm_natAdd_natAdd (c : Fin 6) :
    (coordIndex P).symm (Fin.natAdd P.m' (Fin.natAdd P.m' c)) = .coord c := by
  rw [Equiv.symm_apply_eq]
  simp [coordIndex, layout_coord]

/-- **Reading a vector in the numbering** is reading its three runs. -/
theorem ofFn_coordIndex {α : Type*} (g : Coord P → α) :
    List.ofFn (fun r => g ((coordIndex P).symm r)) =
      List.ofFn (fun r => g (pt6 P r)) ++ List.ofFn (fun r => g (dir6 P r)) ++
        List.ofFn (fun c => g (.coord c)) := by
  change List.ofFn (fun r : Fin (P.m' + (P.m' + 6)) => g ((coordIndex P).symm r)) = _
  rw [List.ofFn_add, List.ofFn_add]
  simp only [List.append_assoc]
  congr 1
  · congr 1; funext i; exact congrArg g (coordIndex_symm_castAdd P i)
  · congr 1
    · congr 1; funext i; exact congrArg g (coordIndex_symm_natAdd_castAdd P i)
    · congr 1; funext i; exact congrArg g (coordIndex_symm_natAdd_natAdd P i)

/-! ## The bits of a downsized vector -/

variable {k : ℕ} (hk : 1 ≤ k)

/-- The numbering of the bits: coordinate by coordinate, `k` bits each. -/
def bitIndex (k : ℕ) : Coord P × Fin k ≃ Fin (pcpDim P * k) :=
  ((coordIndex P).prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The Shoup bits of a vector of `V^pcp`, in the numbering. -/
def flatBits (v : Coord P → (shoupBinField k hk).carrier) : BitStr :=
  ((shoupBinField k hk).vecBits fun r => v ((coordIndex P).symm r)).flatten

theorem vecBits_coordIndex (v : Coord P → (shoupBinField k hk).carrier) :
    (shoupBinField k hk).vecBits (fun r => v ((coordIndex P).symm r)) =
      (shoupBinField k hk).vecBits (ptOf6 P v) ++ (shoupBinField k hk).vecBits (dirOf6 P v) ++
        (shoupBinField k hk).vecBits (seedsOf P v) := by
  simp only [BinField.vecBits]
  rw [← List.map_append, ← List.map_append, ofFn_coordIndex]
  rfl

theorem repr_shoup (a : (shoupBinField k hk).carrier) :
    (List.ofFn fun j : Fin k => decide ((shoupPowerBasis k hk).repr a j = 1)) =
      (shoupBinField k hk).toBits a := by
  rw [← shoupCoordinateEquiv_encoding]
  simp only [shoupPowerBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

theorem bitIndex_symm (r : Fin (pcpDim P)) (j : Fin k) (h : (r : ℕ) * k + j < pcpDim P * k) :
    (bitIndex P k).symm ⟨r * k + j, h⟩ = ((coordIndex P).symm r, j) := by
  rw [Equiv.symm_apply_eq]
  simp only [bitIndex, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.apply_symm_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq]
  exact Fin.ext (by simp [finProdFinEquiv]; ring)

/-- **The bits of the downsized vector** are its coordinates' Shoup bits, in the numbering. -/
theorem toBits_pcp (v : Coord P → (shoupBinField k hk).carrier) :
    toBits (reindexEquiv (bitIndex P k) (downsizeEquiv (shoupPowerBasis k hk) v)) =
      flatBits P hk v := by
  simp only [toBits, flatBits, BinField.vecBits]
  rw [List.ofFn_mul, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext r
  simp only [Function.comp_apply]
  rw [← repr_shoup]
  congr 1
  funext j
  rw [reindexEquiv_apply, bitIndex_symm, downsizeEquiv_apply]

/-- Every bit string of the right length is the bits of a vector of `V^pcp`. -/
theorem exists_flatBits {z : BitStr} (hz : z.length = pcpDim P * k) :
    ∃ v : Coord P → (shoupBinField k hk).carrier, z = flatBits P hk v := by
  refine ⟨(downsizeEquiv (shoupPowerBasis k hk)).symm
    ((reindexEquiv (bitIndex P k)).symm (ofBits _ z)), ?_⟩
  rw [← toBits_pcp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, toBits_ofBits hz]

end MIPRE.AnswerReduction.Pcp

end

end

/- MIPRE.Background.AnswerReduction.Family -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The binary CL family of the answer-reduced sampler

Piece AR-3c of `planning/answer-reduction.md`: the typed CL functions of the answer-reduced
sampler `Ŝ^ar` (`sec:ar-verifier`, `ld_compiler.tex`), over `𝔽₂`, one for each type
`(r, t) ∈ Role × PcpTy`.

* **The PCP half is downsized along the Shoup polynomial basis** (`pcpBin`), whose coordinates
  are the field elements' bits `fld.toBits`, the representation the PCP verifier reads
  (`shoupCoordinateEquiv_encoding`). This is finding 1 of the plan: questions need no change of
  basis before the PCP verifier sees them. Its bits are numbered by `Pcp.bitIndex` (`pcpCl`).
* **The oracle half** is the oracularized sampler's `roleFamily` of the input sampler.
* Both are padded to `L = max (ℓ + 1) 3` levels and put side by side, the oracle half first
  (`cl`, the product `CLFun.prodCL` of `MIPRE/Foundations/CL/ProductSampler`).

`cl_exactlyOn` is the exactness a `CL.TypedSampler` asks for, and `oraclePart_eval`,
`pcpPart_eval` say what the question of a type carries: the oracle's question in the oracle
coordinates, the downsized PCP question in the others.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.CL.CLFun SAT Pcp

/-! ## The family -/

variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k)

/-- The field of the PCP, `F_q` with `q = 2^k`, in its Shoup representation. -/
abbrev Fq := (shoupBinField P.k hk).carrier

/-- The Shoup polynomial basis of `F_q` over `𝔽₂`: its coordinates are the bits of an element. -/
abbrev basis : Module.Basis (Fin P.k) (ZMod 2) (Fq P hk) := shoupPowerBasis P.k hk

/-- The common level `max (ℓ + 1) 3`. -/
abbrev level (ℓ : ℕ) : ℕ := max (ℓ + 1) 3

/-- The dimension of the answer-reduced sampler at index `n`. -/
abbrev dim : ℕ := V.sampler.dim n + Pcp.pcpDim P * P.k

variable [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')

/-- The downsized PCP presentation of a PCP type. -/
def pcpBin (t : PcpTy) : CLFun 𝔽₂ (Coord P × Fin P.k) 3 :=
  (Pcp.pres P S S' t).downsize (basis P hk)

/-- The downsized PCP presentation, on the numbered bits. -/
def pcpCl (t : PcpTy) : CLFun 𝔽₂ (Fin (Pcp.pcpDim P * P.k)) 3 :=
  (pcpBin P hk S S' t).reindex (Pcp.bitIndex P P.k)

/-- **The typed CL function** of the answer-reduced sampler at the type `rt`: the oracle half on
the first coordinates, the PCP half on the rest, at the common level. -/
def cl (rt : Role × PcpTy) : CLFun 𝔽₂ (Fin (dim V n P)) (level ℓ) :=
  prodCL (level ℓ) (roleFamily (V.sampler.cl n) rt.1) (pcpCl P hk S S' rt.2)
    (le_max_left _ _) (le_max_right _ _)

theorem pcpBin_exactlyOn (t : PcpTy) : (pcpBin P hk S S' t).ExactlyOn univ := by
  have h := (Pcp.pres_exactlyOn P S S' t).downsize (basis P hk)
  rwa [Finset.univ_product_univ] at h

theorem pcpCl_exactlyOn (t : PcpTy) : (pcpCl P hk S S' t).ExactlyOn univ := by
  have h := (pcpBin_exactlyOn P hk S S' t).reindex (Pcp.bitIndex P P.k)
  rwa [Finset.map_univ_equiv] at h

theorem cl_exactlyOn (rt : Role × PcpTy) : (cl V n P hk S S' rt).ExactlyOn univ :=
  ExactlyOn.prodCL _ (exactlyOn_roleFamily (V.sampler.cl_exactlyOn n) rt.1)
    (pcpCl_exactlyOn P hk S S' rt.2) _ _

theorem pcpCl_eval (t : PcpTy) (v : Coord P → Fq P hk) :
    (pcpCl P hk S S' t).eval (reindexEquiv (Pcp.bitIndex P P.k) (downsizeEquiv (basis P hk) v)) =
      reindexEquiv (Pcp.bitIndex P P.k) (downsizeEquiv (basis P hk)
        ((Pcp.pres P S S' t).eval v)) := by
  rw [pcpCl, eval_reindex, pcpBin, eval_downsize]

/-! ## What a question carries -/

/-- The oracle coordinates of a vector. -/
def oraclePart (y : Fin (dim V n P) → 𝔽₂) : Fin (V.sampler.dim n) → 𝔽₂ := leftPart y

/-- The PCP coordinates of a vector, read back as a vector of `V^pcp`. -/
def pcpPart (y : Fin (dim V n P) → 𝔽₂) : Coord P → Fq P hk :=
  (downsizeEquiv (basis P hk)).symm ((reindexEquiv (Pcp.bitIndex P P.k)).symm (rightPart y))

theorem eval_cl (rt : Role × PcpTy) (y : Fin (dim V n P) → 𝔽₂) :
    (cl V n P hk S S' rt).eval y = Fin.append ((roleFamily (V.sampler.cl n) rt.1).eval
      (leftPart y)) ((pcpCl P hk S S' rt.2).eval (rightPart y)) := by
  rw [← truncate_self (cl V n P hk S S' rt), cl, eval_truncate_prodCL _
    (exactlyOn_roleFamily (V.sampler.cl_exactlyOn n) rt.1) (pcpCl_exactlyOn P hk S S' rt.2),
    eval_truncate_of_le _ (le_max_left _ _), eval_truncate_of_le _ (le_max_right _ _)]

/-- **The oracle half of a question** is the oracularized sampler's question. -/
theorem oraclePart_eval (rt : Role × PcpTy) (y : Fin (dim V n P) → 𝔽₂) :
    oraclePart V n P ((cl V n P hk S S' rt).eval y)
      = (roleFamily (V.sampler.cl n) rt.1).eval (oraclePart V n P y) := by
  rw [oraclePart, eval_cl, leftPart_append]
  rfl

/-- **The PCP half of a question** is the PCP presentation's question. -/
theorem pcpPart_eval (rt : Role × PcpTy) (y : Fin (dim V n P) → 𝔽₂) :
    pcpPart V n P hk ((cl V n P hk S S' rt).eval y)
      = (Pcp.pres P S S' rt.2).eval (pcpPart V n P hk y) := by
  rw [pcpPart, eval_cl, rightPart_append]
  have : rightPart y = reindexEquiv (Pcp.bitIndex P P.k) (downsizeEquiv (basis P hk)
      (pcpPart V n P hk y)) := by
    simp only [pcpPart, LinearEquiv.apply_symm_apply]
  rw [this, pcpCl_eval]
  simp only [LinearEquiv.symm_apply_apply]

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.Tailored.AnswerReduction.Typed -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/










section

/-!
# The typed tailored data of the answer-reduced game

Paper II's combinatorial answer reduction `𝔄𝔫𝔰ℜ𝔢𝔡` (`defn:combi_ans_red`, II:10285), as typed
tailored data (`MIPRE.Tailored.TypedData`) on the nine types `{A, B, O} × {Point, ALine, DLine}`
(`Role × LIDT.CL.Ty`), at one index of the input verifier. A question carries the oracularized
input question (the seed `z` of the input sampler for the oracle, the original player's question
for an isolated player) and, over `F₂` through the Shoup basis, a question of the seeded
low-degree test on `M = 2^j` variables.

**Answers** (Table tab:Answer_Lengths_combinatorial_ans_red). A role answers a codeword for each of
its slots (`slotsOf`, readable first): the oracle a whole PCP, Alice the two polynomials of the
first answer, Bob those of the second. Each codeword is one field element at a `Point`, the
`d + 1` coefficients of a polynomial at an `ALine`, the `Md + 1` at a `DLine`, each element as its
`t` canonical bits, codeword after codeword. So the readable part of an answer is its first
codewords, as a tailored game requires; `decAns` reads an answer as one of the low-degree test.

**The four checks** (II:10457–10502), each a list of `F₂`-linear constraints on the two answers
with coefficients read off the questions and the readable answers (`cons`):

1. *low degree*: at two questions of the same role, the seeded low-degree test of
   `LIDT.CL.accepts` on the role's codewords (`ldCons`);
2. *consistency*: at two questions of the same low-degree type, one isolated and one oracle, the
   isolated player's codewords are the oracle's in the same slots (`consCons`);
3. *indifference*: at an axis-parallel line in the direction `i`, every codeword whose slot's
   block misses `i` is constant along it (`indCons`);
4. *proof*: at the oracle's point question, the thirteen checks of the PCP at the point
   (`proofCons`) — the formula check and the readable assignment checks as a readable guard, the
   system check as linear equations in the linear values with coefficients read off `g_O`, the
   linear assignment checks as linear equations because `g ↦ g (1 - g)` is `F₂`-linear in
   characteristic `2`.

The *reading* (`cons_iff`): for answers of the types' lengths, the constraints hold exactly when
the four checks hold of the field elements the answers carry (`ArPred`) — the predicate the
completeness and soundness of the game are proved against.

The one departure from the paper is its type graph: complete with loops here, as the repository's
typed games are (§5 of `planning/aldous-lyons-track.md`, "Phase 4 slices"). The low-degree test
then runs at every pair of questions of one role, and only the constants of the soundness proof
change.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.LowDegree.BinaryLinear MIPRE.Tailored.Intro

/-! ## The registers of the low-degree test -/

section Registers

variable (j : ℕ)

/-- The number of coordinates of the low-degree test's registers: the point, the direction, the
seed. -/
abbrev D : ℕ := 2 * 2 ^ j + 1

/-- The registers of the low-degree test on `F_q^{D}`: the point, then the direction, then the
seed. -/
def regs : LIDT.CL.Regs (Fin (D j)) (2 ^ j) where
  pt i := ⟨i, by have := i.2; simp only [D]; omega⟩
  dir i := ⟨2 ^ j + i, by have := i.2; simp only [D]; omega⟩
  coord := ⟨2 * 2 ^ j, by simp only [D]; omega⟩
  pt_injective a b h := Fin.ext (by have h' := congrArg Fin.val h; dsimp only at h'; omega)
  dir_injective a b h := Fin.ext (by have h' := congrArg Fin.val h; dsimp only at h'; omega)
  pt_ne_dir a b h := by
    have := a.2
    have h' := congrArg Fin.val h
    dsimp only at h'
    omega
  pt_ne_coord a h := by
    have := a.2
    have h' := congrArg Fin.val h
    dsimp only at h'
    omega
  dir_ne_coord a h := by
    have := a.2
    have h' := congrArg Fin.val h
    dsimp only at h'
    omega

end Registers

/-! ## Field elements in bit strings -/

variable (t : ℕ) (ht : 1 ≤ t)

/-- The field `F_q`, `q = 2^t`, in its Shoup representation. -/
abbrev Fq : Type := (shoupBinField t ht).carrier

/-- **The field element whose canonical bits start at position `o`** of a bit string, bits beyond
the string read as `0`. -/
def elt (a : BitStr) (o : ℕ) : Fq t ht :=
  (shoupCoordinateEquiv t ht).symm fun i => ofBool (a.getD (o + i) false)

variable {t ht}

theorem fldAt_bitVec {N : ℕ} (z : BitStr) (hz : z.length ≤ N) (o : ℕ) :
    fldAt t ht N o (Intro.bitVec N z) = elt t ht z o := by
  simp only [fldAt, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, elt]
  congr 1
  funext i
  simp [LinearMap.pi_apply, getv_bitVec z hz]

theorem elt_append_left {a b : BitStr} {o : ℕ} (h : o + t ≤ a.length) :
    elt t ht (a ++ b) o = elt t ht a o := by
  simp only [elt]
  congr 1
  funext i
  rw [List.getD_append _ _ _ _ (by omega)]

theorem elt_append_right (a b : BitStr) (o : ℕ) :
    elt t ht (a ++ b) (a.length + o) = elt t ht b o := by
  simp only [elt]
  congr 1
  funext i
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 2
  omega

theorem elt_take {a : BitStr} {n o : ℕ} (h : o + t ≤ n) : elt t ht (a.take n) o = elt t ht a o := by
  simp only [elt]
  congr 1
  funext i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega)]

/-! ## Field equations as constraints -/

variable (t ht) in
/-- **Field equations `E(z) = κ` on `N` answer bits, as constraints**: the coordinate checks of
each equation (`fieldChecks`). -/
def eqsCons {N : ℕ} (es : List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht)) :
    List BitStr :=
  (es.flatMap fun e => fieldChecks t ht e.1 e.2).map LinCheck.toCon

/-- **The constraints of field equations hold exactly when the equations do.** -/
theorem eqsCons_iff {N : ℕ} (es : List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht))
    (z : BitStr) (hz : z.length = N) :
    (∀ c ∈ eqsCons t ht es, Satisfies c (z ++ [true])) ↔
      ∀ e ∈ es, e.1 (Intro.bitVec N z) = e.2 := by
  constructor
  · intro h e he
    refine (forall_fieldChecks_iff e.1 e.2 _).1 fun χ hχ => ?_
    exact (satisfies_toCon_iff χ z hz).1
      (h χ.toCon (List.mem_map.2 ⟨χ, List.mem_flatMap.2 ⟨e, he, hχ⟩, rfl⟩))
  · intro h c hc
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hc
    obtain ⟨e, he, hχe⟩ := List.mem_flatMap.1 hχ
    exact (satisfies_toCon_iff χ z hz).2 ((forall_fieldChecks_iff e.1 e.2 _).2 (h e he) χ hχe)

/-- `g ↦ g (1 - g)`, which is `F₂`-linear in characteristic `2`: the left side of an assignment
check (eq:PCP_check_1_ansred). -/
def certLin : Fq t ht →ₗ[ZMod 2] Fq t ht where
  toFun g := g * (1 - g)
  map_add' g h := by
    have h2 : (2 : Fq t ht) = 0 := CharTwo.two_eq_zero
    linear_combination (-(g * h)) * h2
  map_smul' c g := by
    rcases binary_eq_zero_or_one c with rfl | rfl <;> simp

@[simp] theorem certLin_apply (g : Fq t ht) : certLin g = g * (1 - g) := rfl

/-- Multiplication by a field element, as an `F₂`-linear map. -/
abbrev mulL (α : Fq t ht) : Fq t ht →ₗ[ZMod 2] Fq t ht := LinearMap.mulLeft (ZMod 2) α

/-! ## The layout of the answers -/

variable (t ht) (j d : ℕ) (L : PcpDims)

/-- The number of field elements of a codeword at a question of the low-degree type `S`: one
value, or the coefficients of a polynomial of degree at most `d` or `M d`. -/
def ncoef : LIDT.CL.Ty → ℕ
  | .point => 1
  | .aline => d + 1
  | .dline => 2 ^ j * d + 1

theorem ncoef_pos (S : LIDT.CL.Ty) : 0 < ncoef j d S := by
  cases S <;> simp [ncoef]

/-- The number of readable bits of an answer at a type. -/
def lenR (u : Role × LIDT.CL.Ty) : ℕ := (rOf L u.1).length * ncoef j d u.2 * t

/-- The number of linear bits of an answer at a type. -/
def lenL (u : Role × LIDT.CL.Ty) : ℕ := (lOf L u.1).length * ncoef j d u.2 * t

/-- The number of bits of an answer at a type. -/
def len (u : Role × LIDT.CL.Ty) : ℕ := lenR t j d L u + lenL t j d L u

theorem len_eq (u : Role × LIDT.CL.Ty) :
    len t j d L u = (slotsOf L u.1).length * ncoef j d u.2 * t := by
  simp only [len, lenR, lenL, slotsOf, List.length_append]
  ring

theorem lenR_le_len (u : Role × LIDT.CL.Ty) : lenR t j d L u ≤ len t j d L u :=
  Nat.le_add_right _ _

/-- **The `e`-th field element of the `c`-th codeword** of an answer at the low-degree type
`S`. -/
def cw (S : LIDT.CL.Ty) (a : BitStr) (c e : ℕ) : Fq t ht :=
  elt t ht a ((c * ncoef j d S + e) * t)

/-- **An answer read as an answer of the low-degree test**, with the role's codewords. -/
def decAns (r : Role) : (S : LIDT.CL.Ty) → BitStr →
    LIDT.CL.Answer (Fq t ht) (2 ^ j) d (slotsOf L r).length
  | .point, a => .values fun c => cw t ht j d .point a c 0
  | .aline, a => .apolys fun c e => cw t ht j d .aline a c e
  | .dline, a => .dpolys fun c e => cw t ht j d .dline a c e

/-- **The values of the oracle's slots** in a point answer. -/
def vals (a : BitStr) (s : Slot L) : Fq t ht := cw t ht j d .point a (idxO s) 0

/-! ## The questions -/

variable (rV : ℕ)

/-- The oracularized input question a typed question carries, `F₂^{r}`. -/
def rolePart (y : Fin (rV + D j * t) → 𝔽₂) : Fin rV → 𝔽₂ := leftPart y

/-- The low-degree vector a typed question carries, read back over `F_q`. -/
def ldPart (y : Fin (rV + D j * t) → 𝔽₂) : Fin (D j) → Fq t ht :=
  (downsizeEquiv (shoupPowerBasis t ht)).symm ((reindexEquiv finProdFinEquiv).symm (rightPart y))

variable {hM : 2 ^ j ∣ Fintype.card (Fq t ht)} (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM)

/-- **The question of the low-degree test** a typed question of the low-degree type `S`
carries. -/
def ldQ (S : LIDT.CL.Ty) (y : Fin (rV + D j * t) → 𝔽₂) : LIDT.CL.Question (Fq t ht) (2 ^ j) :=
  (regs j).questionOf sel S (ldPart t ht j rV y)

/-! ## The four checks -/

section Checks

variable {t ht j d L}

/-- The equations that two answers at offsets `0` and `Na` agree on `k` codewords of `nc`
elements. -/
def ldEq (N Na k nc : ℕ) : List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht) :=
  (List.range k).flatMap fun c => (List.range nc).map fun e =>
    (fldAt t ht N ((c * nc + e) * t) - fldAt t ht N (Na + (c * nc + e) * t), 0)

/-- The equations that the `k` line polynomials of `nc` coefficients at offset `oL`, evaluated at
`α`, are the `k` values at offset `oP`. -/
def ldLine (N k nc oL oP : ℕ) (α : Fq t ht) :
    List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht) :=
  (List.range k).map fun c =>
    (∑ e ∈ Finset.range nc, mulL (α ^ e) ∘ₗ fldAt t ht N (oL + (c * nc + e) * t) -
      fldAt t ht N (oP + c * t), 0)

variable (j d hM) in
/-- **The low-degree checks** at two questions of one role with `k` codewords, the first answer
of `Na` bits: the subtests of `LIDT.CL.subtests` — equal answers at equal types, the line
polynomials against the point values when a point lies on a line, and nothing at an axis-parallel
line against a diagonal one. -/
def ldCons (k Na N : ℕ) : LIDT.CL.Question (Fq t ht) (2 ^ j) →
    LIDT.CL.Question (Fq t ht) (2 ^ j) → List BitStr
  | .point _, .point _ => eqsCons t ht (ldEq N Na k 1)
  | .aline _ _, .aline _ _ => eqsCons t ht (ldEq N Na k (d + 1))
  | .dline _ _ _, .dline _ _ _ => eqsCons t ht (ldEq N Na k (2 ^ j * d + 1))
  | .aline u₀ s, .point x =>
      guardCons (decide (∃ τ : Fq t ht, x = u₀ + τ • Pi.single (LIDT.CL.chi hM s) 1)) N ++
        eqsCons t ht (ldLine N k (d + 1) 0 Na
          (LIDT.CL.lineParam u₀ (Pi.single (LIDT.CL.chi hM s) 1) x))
  | .point x, .aline u₀ s =>
      guardCons (decide (∃ τ : Fq t ht, x = u₀ + τ • Pi.single (LIDT.CL.chi hM s) 1)) N ++
        eqsCons t ht (ldLine N k (d + 1) Na 0
          (LIDT.CL.lineParam u₀ (Pi.single (LIDT.CL.chi hM s) 1) x))
  | .dline u₀ _ v, .point x =>
      guardCons (decide (∃ τ : Fq t ht, x = u₀ + τ • v)) N ++
        eqsCons t ht (ldLine N k (2 ^ j * d + 1) 0 Na (LIDT.CL.lineParam u₀ v x))
  | .point x, .dline u₀ _ v =>
      guardCons (decide (∃ τ : Fq t ht, x = u₀ + τ • v)) N ++
        eqsCons t ht (ldLine N k (2 ^ j * d + 1) Na 0 (LIDT.CL.lineParam u₀ v x))
  | _, _ => []

variable (L) in
/-- The equations that an isolated role's codewords of `nc` elements at offset `oI` are the
oracle's in the same slots, at offset `oO`. -/
def consEqs (N oI oO nc : ℕ) (r : Role) :
    List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht) :=
  (List.finRange (slotsOf L r).length).flatMap fun (c : Fin (slotsOf L r).length) =>
    (List.range nc).map fun e =>
      (fldAt t ht N (oI + ((c : ℕ) * nc + e) * t) -
        fldAt t ht N (oO + (idxO ((slotsOf L r).get c) * nc + e) * t), 0)

variable (t ht j d L) in
/-- **The consistency checks** at two questions of the low-degree type `S`, the first answer of
`Na` bits: at an isolated role and the oracle, in either order, the isolated player's codewords
are the oracle's in the same slots. -/
def consCons (Na N : ℕ) (S : LIDT.CL.Ty) : Role → Role → List BitStr
  | .alice, .oracle => eqsCons t ht (consEqs L N 0 Na (ncoef j d S) .alice)
  | .bob, .oracle => eqsCons t ht (consEqs L N 0 Na (ncoef j d S) .bob)
  | .oracle, .alice => eqsCons t ht (consEqs L N Na 0 (ncoef j d S) .alice)
  | .oracle, .bob => eqsCons t ht (consEqs L N Na 0 (ncoef j d S) .bob)
  | _, _ => []

variable (j) in
/-- **The block of a slot** among the low-degree test's `M` variables. -/
def blockM (hLM : L.m ≤ 2 ^ j) (s : Slot L) : Finset (Fin (2 ^ j)) :=
  Finset.univ.image (Fin.castLE hLM ∘ s.emb)

variable (hLM : L.m ≤ 2 ^ j)

variable (d L) in
/-- The equations that the codewords of a role at offset `o` whose blocks miss the direction `i`
have their coefficients `1, …, d` zero. -/
def indEqs (N o : ℕ) (r : Role) (i : Fin (2 ^ j)) :
    List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht) :=
  (List.finRange (slotsOf L r).length).flatMap fun (c : Fin (slotsOf L r).length) =>
    if i ∈ blockM j hLM ((slotsOf L r).get c) then [] else
      (List.range d).map fun e => (fldAt t ht N (o + ((c : ℕ) * (d + 1) + (e + 1)) * t), 0)

variable (j d L hM) in
/-- **The indifference checks** of one answer, of a role, at offset `o`: at an axis-parallel line,
the codewords whose blocks miss its direction are constant along it. -/
def indCons (N o : ℕ) (r : Role) : LIDT.CL.Question (Fq t ht) (2 ^ j) → List BitStr
  | .aline _ s => eqsCons t ht (indEqs d L hLM N o r (LIDT.CL.chi hM s))
  | _ => []

variable (L) in
/-- The point of the PCP's variables a point of the test's carries: its first `m`
coordinates. -/
def ptm (p : Fin (2 ^ j) → Fq t ht) : Fin L.m → Fq t ht := p ∘ Fin.castLE hLM

variable (L) in
/-- The equations the linear values of an oracle's point answer at offset `o` must satisfy, given
the readable value `wO` of `g_O`, at the point `p` of the PCP's variables: the system check and
the three linear assignment checks. -/
def proofEqs (N o : ℕ) (wO : Fq t ht) (p : Fin L.m → Fq t ht) :
    List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht) :=
  let v : Slot L → (Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht := fun s => fldAt t ht N (o + idxO s * t)
  let x := p ∘ L.vO
  let asg : (k : ℕ) → (Fin k → Fin L.m) → Slot L → (Fin k → Slot L) →
      ((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht := fun _ e g β =>
    (certLin ∘ₗ v g - ∑ i, mulL ((p ∘ e) i * (1 - (p ∘ e) i)) ∘ₗ v (β i), 0)
  [(mulL (wO * x (L.oSgn 0)) ∘ₗ v .gLa + mulL (wO * x (L.oSgn 1)) ∘ₗ v .gLb +
      ∑ k : Fin 3, mulL (wO * x (L.oSgn (2 + k.castLE (by decide)))) ∘ₗ v (.gL k) -
      ∑ X, mulL (x X * (1 - x X)) ∘ₗ v (.αL X), wO * x (L.oSgn 5)),
    asg L.ℓ (L.vO ∘ L.oA) .gLa Slot.βLa, asg L.ℓ (L.vO ∘ L.oB) .gLb Slot.βLb] ++
    (List.finRange 3).map fun k => asg L.dm (L.vO ∘ L.oL k) (.gL k) (Slot.βL k)

variable (j d L) in
/-- **The proof check** of an oracle's point answer at offset `o`, read through its readable part
`aR`, against the circuit polynomial `T` at the point `p` of the test's variables: the readable
checks as a guard, then the equations the linear values enter. -/
def proofCons (N o : ℕ) (T : MvPolynomial (Fin L.m) (Fq t ht)) (p : Fin (2 ^ j) → Fq t ht)
    (aR : BitStr) : List BitStr :=
  guardCons (decide (PassesR T (vals t ht j d L aR) (ptm L hLM p))) N ++
    eqsCons t ht (proofEqs L N o (vals t ht j d L aR .gO) (ptm L hLM p))

end Checks

/-! ## The typed tailored data -/

variable (hLM : L.m ≤ 2 ^ j) (circ : (Fin rV → 𝔽₂) → MvPolynomial (Fin L.m) (Fq t ht))

/-- **The constraints at a pair of typed questions**, from the readable answers: the low-degree
checks at one role, the consistency checks at one low-degree type, the indifference checks of each
answer, and the proof check of each oracle point answer. None unless the readable answers have
their types' readable lengths, as they always do in the game. -/
def cons (u v : CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (rV + D j * t))) (aR bR : BitStr) :
    List BitStr :=
  if aR.length = lenR t j d L u.1 ∧ bR.length = lenR t j d L v.1 then
    (if u.1.1 = v.1.1 then
      ldCons j d hM (slotsOf L u.1.1).length (len t j d L u.1) (len t j d L u.1 + len t j d L v.1)
        (ldQ t ht j rV sel u.1.2 u.2) (ldQ t ht j rV sel v.1.2 v.2) else []) ++
    (if u.1.2 = v.1.2 then
      consCons t ht j d L (len t j d L u.1) (len t j d L u.1 + len t j d L v.1) u.1.2 u.1.1 v.1.1
      else []) ++
    indCons j d L hM hLM (len t j d L u.1 + len t j d L v.1) 0 u.1.1
      (ldQ t ht j rV sel u.1.2 u.2) ++
    indCons j d L hM hLM (len t j d L u.1 + len t j d L v.1) (len t j d L u.1) v.1.1
      (ldQ t ht j rV sel v.1.2 v.2) ++
    (if u.1 = (.oracle, .point) then
      proofCons j d L hLM (len t j d L u.1 + len t j d L v.1) 0 (circ (rolePart t j rV u.2))
        (ldQ t ht j rV sel u.1.2 u.2).base aR else []) ++
    (if v.1 = (.oracle, .point) then
      proofCons j d L hLM (len t j d L u.1 + len t j d L v.1) (len t j d L u.1)
        (circ (rolePart t j rV v.2)) (ldQ t ht j rV sel v.1.2 v.2).base bR else [])
  else []

/-- **The typed tailored data of the answer-reduced game.** -/
def tdata : TypedData (Role × LIDT.CL.Ty) (Fin (rV + D j * t)) where
  lenR := lenR t j d L
  lenL := lenL t j d L
  cons := cons t ht j d L rV sel hLM circ

/-! ## The four checks, on field elements -/

/-- An isolated role's answer `a` agrees with the oracle's `b` in the role's slots, at the
low-degree type `S`. -/
def IsoAgrees (r : Role) (S : LIDT.CL.Ty) (a b : BitStr) : Prop :=
  ∀ c : Fin (slotsOf L r).length, ∀ e < ncoef j d S,
    cw t ht j d S a c e = cw t ht j d S b (idxO ((slotsOf L r).get c)) e

/-- **The consistency check** at two roles, at one low-degree type. -/
def ConsOK (S : LIDT.CL.Ty) (a b : BitStr) : Role → Role → Prop
  | .alice, .oracle => IsoAgrees t ht j d L .alice S a b
  | .bob, .oracle => IsoAgrees t ht j d L .bob S a b
  | .oracle, .alice => IsoAgrees t ht j d L .alice S b a
  | .oracle, .bob => IsoAgrees t ht j d L .bob S b a
  | _, _ => True

variable (hM) in
/-- **The indifference check** of an answer of a role: at an axis-parallel line, the codewords
whose blocks miss its direction have their coefficients `1, …, d` zero. -/
def IndOK (r : Role) (a : BitStr) : LIDT.CL.Question (Fq t ht) (2 ^ j) → Prop
  | .aline _ s => ∀ c : Fin (slotsOf L r).length,
      LIDT.CL.chi hM s ∉ blockM j hLM ((slotsOf L r).get c) →
        ∀ e < d, cw t ht j d .aline a c (e + 1) = 0
  | _ => True

/-- **The answer-reduced predicate on field elements**: the four checks at a pair of typed
questions. -/
def ArPred (u v : CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (rV + D j * t)))
    (a b : BitStr) : Prop :=
  (∀ r, u.1.1 = r → v.1.1 = r →
    LIDT.CL.accepts hM (ldQ t ht j rV sel u.1.2 u.2) (ldQ t ht j rV sel v.1.2 v.2)
      (decAns t ht j d L r u.1.2 a) (decAns t ht j d L r v.1.2 b) = true) ∧
  (u.1.2 = v.1.2 → ConsOK t ht j d L u.1.2 a b u.1.1 v.1.1) ∧
  IndOK t ht j d L hM hLM u.1.1 a (ldQ t ht j rV sel u.1.2 u.2) ∧
  IndOK t ht j d L hM hLM v.1.1 b (ldQ t ht j rV sel v.1.2 v.2) ∧
  (u.1 = (.oracle, .point) → PassesV (circ (rolePart t j rV u.2)) (vals t ht j d L a)
    (ptm L hLM (ldQ t ht j rV sel u.1.2 u.2).base)) ∧
  (v.1 = (.oracle, .point) → PassesV (circ (rolePart t j rV v.2)) (vals t ht j d L b)
    (ptm L hLM (ldQ t ht j rV sel v.1.2 v.2).base))

/-! ## Reading the constraints -/

section Read

variable {t ht j d L}

theorem fldAt_left {a b : BitStr} {N o : ℕ} (hN : a.length + b.length = N)
    (h : o + t ≤ a.length) : fldAt t ht N o (Intro.bitVec N (a ++ b)) = elt t ht a o := by
  rw [fldAt_bitVec _ (by rw [List.length_append]; omega), elt_append_left h]

theorem fldAt_right {a b : BitStr} {N Na : ℕ} (ha : a.length = Na) (hN : Na + b.length = N)
    (o : ℕ) : fldAt t ht N (Na + o) (Intro.bitVec N (a ++ b)) = elt t ht b o := by
  subst ha
  rw [fldAt_bitVec _ (by rw [List.length_append]; omega), elt_append_right]

theorem off_add_le {k nc c e : ℕ} (hc : c < k) (he : e < nc) :
    (c * nc + e) * t + t ≤ k * nc * t := by
  have h1 : c * nc + e + 1 ≤ k * nc := by
    have : (c + 1) * nc ≤ k * nc := Nat.mul_le_mul_right _ hc
    nlinarith
  calc (c * nc + e) * t + t = (c * nc + e + 1) * t := by ring
    _ ≤ k * nc * t := Nat.mul_le_mul_right _ h1

/-- **The equality equations**, read. -/
theorem ldEq_iff {a b : BitStr} {N Na k nc : ℕ} (ha : a.length = Na) (hN : Na + b.length = N)
    (hk : Na = k * nc * t) :
    (∀ e ∈ ldEq (t := t) (ht := ht) N Na k nc, e.1 (Intro.bitVec N (a ++ b)) = e.2) ↔
      ∀ c < k, ∀ e < nc, elt t ht a ((c * nc + e) * t) = elt t ht b ((c * nc + e) * t) := by
  simp only [ldEq, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h c hc e he
    have := h _ ⟨c, hc, e, he, rfl⟩
    dsimp only at this
    rw [LinearMap.sub_apply, fldAt_left (by omega) (by rw [ha, hk]; exact off_add_le hc he),
      fldAt_right ha hN] at this
    exact sub_eq_zero.1 this
  · rintro h _ ⟨c, hc, e, he, rfl⟩
    dsimp only
    rw [LinearMap.sub_apply, fldAt_left (by omega) (by rw [ha, hk]; exact off_add_le hc he),
      fldAt_right ha hN, h c hc e he, sub_self]

theorem ldLine_apply {N nc oL oP : ℕ} (α : Fq t ht) (c : ℕ) (v : Fin N → ZMod 2) :
    (∑ e ∈ Finset.range nc, mulL (α ^ e) ∘ₗ fldAt t ht N (oL + (c * nc + e) * t) -
      fldAt t ht N (oP + c * t)) v =
      ∑ e ∈ Finset.range nc, α ^ e * fldAt t ht N (oL + (c * nc + e) * t) v -
        fldAt t ht N (oP + c * t) v := by
  rw [LinearMap.sub_apply, LinearMap.sum_apply]
  rfl

/-- **The line equations, the line answer first**, read. -/
theorem ldLine_iff_ab {a b : BitStr} {N Na k nc : ℕ} (α : Fq t ht) (ha : a.length = Na)
    (hN : Na + b.length = N) (hk : Na = k * nc * t) :
    (∀ e ∈ ldLine (t := t) (ht := ht) N k nc 0 Na α, e.1 (Intro.bitVec N (a ++ b)) = e.2) ↔
      ∀ c < k, ∑ e ∈ Finset.range nc, α ^ e * elt t ht a ((c * nc + e) * t) =
        elt t ht b (c * t) := by
  have key : ∀ c < k, (∑ e ∈ Finset.range nc, α ^ e * fldAt t ht N (0 + (c * nc + e) * t)
      (Intro.bitVec N (a ++ b)) - fldAt t ht N (Na + c * t) (Intro.bitVec N (a ++ b))) =
      ∑ e ∈ Finset.range nc, α ^ e * elt t ht a ((c * nc + e) * t) - elt t ht b (c * t) := by
    intro c hc
    rw [fldAt_right ha hN]
    refine congrArg (fun z : Fq t ht => z - elt t ht b (c * t)) ?_
    refine Finset.sum_congr rfl fun e he => ?_
    rw [zero_add, fldAt_left (by omega)
      (by rw [ha, hk]; exact off_add_le hc (Finset.mem_range.1 he))]
  simp only [ldLine, List.mem_map, List.mem_range]
  constructor
  · intro h c hc
    have := h _ ⟨c, hc, rfl⟩
    dsimp only at this
    rw [ldLine_apply, key c hc] at this
    exact sub_eq_zero.1 this
  · rintro h _ ⟨c, hc, rfl⟩
    dsimp only
    rw [ldLine_apply, key c hc, h c hc, sub_self]

/-- **The line equations, the point answer first**, read. -/
theorem ldLine_iff_ba {a b : BitStr} {N Na k nc : ℕ} (α : Fq t ht) (ha : a.length = Na)
    (hN : Na + b.length = N) (hk : Na = k * 1 * t) :
    (∀ e ∈ ldLine (t := t) (ht := ht) N k nc Na 0 α, e.1 (Intro.bitVec N (a ++ b)) = e.2) ↔
      ∀ c < k, ∑ e ∈ Finset.range nc, α ^ e * elt t ht b ((c * nc + e) * t) =
        elt t ht a (c * t) := by
  have key : ∀ c < k, (∑ e ∈ Finset.range nc, α ^ e * fldAt t ht N (Na + (c * nc + e) * t)
      (Intro.bitVec N (a ++ b)) - fldAt t ht N (0 + c * t) (Intro.bitVec N (a ++ b))) =
      ∑ e ∈ Finset.range nc, α ^ e * elt t ht b ((c * nc + e) * t) - elt t ht a (c * t) := by
    intro c hc
    have hle : c * t + t ≤ a.length := by
      have := off_add_le (t := t) (nc := 1) (e := 0) hc Nat.one_pos
      rw [ha, hk]; simpa using this
    rw [zero_add, fldAt_left (by omega) hle]
    refine congrArg (fun z : Fq t ht => z - elt t ht a (c * t)) ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [fldAt_right ha hN]
  simp only [ldLine, List.mem_map, List.mem_range]
  constructor
  · intro h c hc
    have := h _ ⟨c, hc, rfl⟩
    dsimp only at this
    rw [ldLine_apply, key c hc] at this
    exact sub_eq_zero.1 this
  · rintro h _ ⟨c, hc, rfl⟩
    dsimp only
    rw [ldLine_apply, key c hc, h c hc, sub_self]

end Read

section ReadLD

variable {t ht j d L}

theorem cw_point (a : BitStr) (c : ℕ) : cw t ht j d .point a c 0 = elt t ht a (c * t) := by
  simp [cw, ncoef]

theorem eval_cw (S : LIDT.CL.Ty) (a : BitStr) (c n : ℕ) (hn : ncoef j d S = n + 1)
    (α : Fq t ht) :
    LIDT.LinePoly.eval (fun e : Fin (n + 1) => cw t ht j d S a c e) α =
      ∑ e ∈ Finset.range (n + 1), α ^ e * elt t ht a ((c * (n + 1) + e) * t) := by
  rw [LIDT.LinePoly.eval,
    ← Fin.sum_univ_eq_sum_range (fun e => α ^ e * elt t ht a ((c * (n + 1) + e) * t))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cw, hn, mul_comm]

/-- **The low-degree checks**, read: for answers of their types' lengths, at two questions of
one role, they hold exactly when the seeded low-degree test accepts the answers read as answers of
the test. -/
theorem ldCons_iff (r : Role) (S1 S2 : LIDT.CL.Ty) (x y : Fin (D j) → Fq t ht) {a b : BitStr}
    (ha : a.length = len t j d L (r, S1)) (hb : b.length = len t j d L (r, S2)) :
    (∀ c ∈ ldCons j d hM (slotsOf L r).length (len t j d L (r, S1))
        (len t j d L (r, S1) + len t j d L (r, S2))
        ((regs j).questionOf sel S1 x) ((regs j).questionOf sel S2 y),
        Satisfies c (a ++ b ++ [true])) ↔
      LIDT.CL.accepts hM ((regs j).questionOf sel S1 x) ((regs j).questionOf sel S2 y)
        (decAns t ht j d L r S1 a) (decAns t ht j d L r S2 b) = true := by
  have hz : (a ++ b).length = len t j d L (r, S1) + len t j d L (r, S2) := by
    rw [List.length_append, ha, hb]
  have hN : len t j d L (r, S1) + b.length = len t j d L (r, S1) + len t j d L (r, S2) := by
    rw [hb]
  have hNa := len_eq t j d L (r, S1)
  cases S1 <;> cases S2 <;>
    simp only [LIDT.CL.Regs.questionOf, ldCons, decAns, LIDT.CL.accepts,
      LIDT.CL.Question.fmtOk, LIDT.CL.subtests, LIDT.CL.lineVsPoint, Bool.true_and,
      decide_eq_true_eq] at hNa ⊢
  · -- two points
    rw [eqsCons_iff _ _ hz, ldEq_iff ha hN (by rw [hNa]; rfl)]
    constructor
    · intro h
      funext c
      exact h c c.2 0 Nat.one_pos
    · intro h c hc e he
      obtain rfl : e = 0 := by omega
      exact congrFun h ⟨c, hc⟩
  · -- a point, then an axis-parallel line
    rw [List.forall_mem_append, guardCons_iff, decide_eq_true_eq, eqsCons_iff _ _ hz,
      ldLine_iff_ba _ ha hN (by rw [hNa]; rfl)]
    refine and_congr_right fun _ => ⟨fun h c => ?_, fun h c hc => ?_⟩
    · rw [eval_cw (t := t) (ht := ht) (j := j) (d := d) .aline b c d rfl, h c c.2, cw_point]
    · have := h ⟨c, hc⟩
      rwa [eval_cw (t := t) (ht := ht) (j := j) (d := d) .aline b c d rfl, cw_point] at this
  · -- a point, then a diagonal line
    rw [List.forall_mem_append, guardCons_iff, decide_eq_true_eq, eqsCons_iff _ _ hz,
      ldLine_iff_ba _ ha hN (by rw [hNa]; rfl)]
    refine and_congr_right fun _ => ⟨fun h c => ?_, fun h c hc => ?_⟩
    · rw [eval_cw (t := t) (ht := ht) (j := j) (d := d) .dline b c (2 ^ j * d) rfl, h c c.2,
        cw_point]
    · have := h ⟨c, hc⟩
      rwa [eval_cw (t := t) (ht := ht) (j := j) (d := d) .dline b c (2 ^ j * d) rfl,
        cw_point] at this
  · -- an axis-parallel line, then a point
    rw [List.forall_mem_append, guardCons_iff, decide_eq_true_eq, eqsCons_iff _ _ hz,
      ldLine_iff_ab _ ha hN (by rw [hNa]; rfl)]
    refine and_congr_right fun _ => ⟨fun h c => ?_, fun h c hc => ?_⟩
    · rw [eval_cw (t := t) (ht := ht) (j := j) (d := d) .aline a c d rfl, h c c.2, cw_point]
    · have := h ⟨c, hc⟩
      rwa [eval_cw (t := t) (ht := ht) (j := j) (d := d) .aline a c d rfl, cw_point] at this
  · -- two axis-parallel lines
    rw [eqsCons_iff _ _ hz, ldEq_iff ha hN (by rw [hNa]; rfl)]
    constructor
    · intro h
      funext c e
      exact h c c.2 e e.2
    · intro h c hc e he
      exact congrFun (congrFun h ⟨c, hc⟩) ⟨e, he⟩
  · -- an axis-parallel line, then a diagonal one
    simp
  · -- a diagonal line, then a point
    rw [List.forall_mem_append, guardCons_iff, decide_eq_true_eq, eqsCons_iff _ _ hz,
      ldLine_iff_ab _ ha hN (by rw [hNa]; rfl)]
    refine and_congr_right fun _ => ⟨fun h c => ?_, fun h c hc => ?_⟩
    · rw [eval_cw (t := t) (ht := ht) (j := j) (d := d) .dline a c (2 ^ j * d) rfl, h c c.2,
        cw_point]
    · have := h ⟨c, hc⟩
      rwa [eval_cw (t := t) (ht := ht) (j := j) (d := d) .dline a c (2 ^ j * d) rfl,
        cw_point] at this
  · -- a diagonal line, then an axis-parallel one
    simp
  · -- two diagonal lines
    rw [eqsCons_iff _ _ hz, ldEq_iff ha hN (by rw [hNa]; rfl)]
    constructor
    · intro h
      funext c e
      exact h c c.2 e e.2
    · intro h c hc e he
      exact congrFun (congrFun h ⟨c, hc⟩) ⟨e, he⟩


end ReadLD

/-! ### Consistency -/

section ReadCons

variable {t ht j d L}

/-- The consistency equations, the isolated answer first, read. -/
theorem consEqs_iff_io (r : Role) {a b : BitStr} {N Na nc : ℕ} (ha : a.length = Na)
    (hN : Na + b.length = N) (hk : Na = (slotsOf L r).length * nc * t) :
    (∀ e ∈ consEqs (t := t) (ht := ht) L N 0 Na nc r, e.1 (Intro.bitVec N (a ++ b)) = e.2) ↔
      ∀ c : Fin (slotsOf L r).length, ∀ e < nc, elt t ht a ((c * nc + e) * t) =
        elt t ht b ((idxO ((slotsOf L r).get c) * nc + e) * t) := by
  simp only [consEqs, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange,
    true_and]
  constructor
  · intro h c e he
    have := h _ ⟨c, e, he, rfl⟩
    dsimp only at this
    rw [LinearMap.sub_apply, zero_add,
      fldAt_left (by omega) (by rw [ha, hk]; exact off_add_le c.2 he), fldAt_right ha hN] at this
    exact sub_eq_zero.1 this
  · rintro h _ ⟨c, e, he, rfl⟩
    dsimp only
    rw [LinearMap.sub_apply, zero_add,
      fldAt_left (by omega) (by rw [ha, hk]; exact off_add_le c.2 he), fldAt_right ha hN,
      h c e he, sub_self]

/-- The consistency equations, the oracle's answer first, read. -/
theorem consEqs_iff_oi (r : Role) {a b : BitStr} {N Na nc : ℕ} (ha : a.length = Na)
    (hN : Na + b.length = N) (hk : Na = (slotsOf L .oracle).length * nc * t) :
    (∀ e ∈ consEqs (t := t) (ht := ht) L N Na 0 nc r, e.1 (Intro.bitVec N (a ++ b)) = e.2) ↔
      ∀ c : Fin (slotsOf L r).length, ∀ e < nc, elt t ht b ((c * nc + e) * t) =
        elt t ht a ((idxO ((slotsOf L r).get c) * nc + e) * t) := by
  simp only [consEqs, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange,
    true_and]
  constructor
  · intro h c e he
    have := h _ ⟨c, e, he, rfl⟩
    dsimp only at this
    rw [LinearMap.sub_apply, zero_add, fldAt_right ha hN,
      fldAt_left (by omega) (by rw [ha, hk]; exact off_add_le (idxO_lt _) he)] at this
    exact sub_eq_zero.1 this
  · rintro h _ ⟨c, e, he, rfl⟩
    dsimp only
    rw [LinearMap.sub_apply, zero_add, fldAt_right ha hN,
      fldAt_left (by omega) (by rw [ha, hk]; exact off_add_le (idxO_lt _) he), h c e he,
      sub_self]

/-- **The consistency checks**, read. -/
theorem consCons_iff (S : LIDT.CL.Ty) (r1 r2 : Role) {a b : BitStr}
    (ha : a.length = len t j d L (r1, S)) (hb : b.length = len t j d L (r2, S)) :
    (∀ c ∈ consCons t ht j d L (len t j d L (r1, S)) (len t j d L (r1, S) + len t j d L (r2, S))
        S r1 r2, Satisfies c (a ++ b ++ [true])) ↔ ConsOK t ht j d L S a b r1 r2 := by
  have hz : (a ++ b).length = len t j d L (r1, S) + len t j d L (r2, S) := by
    rw [List.length_append, ha, hb]
  have hN : len t j d L (r1, S) + b.length = len t j d L (r1, S) + len t j d L (r2, S) := by
    rw [hb]
  have hNa := len_eq t j d L (r1, S)
  cases r1 <;> cases r2 <;> simp only [consCons, ConsOK, IsoAgrees] at hNa ⊢ <;>
    first
    | (rw [eqsCons_iff _ _ hz, consEqs_iff_io _ ha hN hNa]; rfl)
    | (rw [eqsCons_iff _ _ hz, consEqs_iff_oi _ ha hN hNa]; rfl)
    | simp

end ReadCons

/-! ### Indifference -/

section ReadInd

variable {t ht j d L}

/-- The indifference equations of an answer at offset `o`, read, through the answer's reading
`X` there. -/
theorem indEqs_iff (r : Role) (i : Fin (2 ^ j)) {N o : ℕ} (v : Fin N → ZMod 2) (X : BitStr)
    (hX : ∀ c : Fin (slotsOf L r).length, ∀ e < d,
      fldAt t ht N (o + (c * (d + 1) + (e + 1)) * t) v = elt t ht X ((c * (d + 1) + (e + 1)) * t)) :
    (∀ e ∈ indEqs (t := t) (ht := ht) d L hLM N o r i, e.1 v = e.2) ↔
      ∀ c : Fin (slotsOf L r).length, i ∉ blockM j hLM ((slotsOf L r).get c) →
        ∀ e < d, elt t ht X ((c * (d + 1) + (e + 1)) * t) = 0 := by
  simp only [indEqs, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro h c hc e he
    have := h _ ⟨c, by
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc)]
      exact List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩
    dsimp only at this
    rwa [hX c e he] at this
  · rintro h _ ⟨c, hmem⟩
    by_cases hc : i ∈ blockM j hLM ((slotsOf L r).get c)
    · rw [if_pos hc] at hmem
      simp at hmem
    · rw [if_neg hc] at hmem
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
      dsimp only
      rw [hX c e (List.mem_range.1 he)]
      exact h c hc e (List.mem_range.1 he)

/-- **The indifference checks of the first answer**, read. -/
theorem indCons_iff_a (r : Role) (S : LIDT.CL.Ty) (x : Fin (D j) → Fq t ht) {a b : BitStr} {N : ℕ}
    (ha : a.length = len t j d L (r, S)) (hN : a.length + b.length = N) :
    (∀ c ∈ indCons j d L hM hLM N 0 r ((regs j).questionOf sel S x),
        Satisfies c (a ++ b ++ [true])) ↔
      IndOK t ht j d L hM hLM r a ((regs j).questionOf sel S x) := by
  have hz : (a ++ b).length = N := by rw [List.length_append, hN]
  have hNa := len_eq t j d L (r, S)
  cases S <;> simp only [LIDT.CL.Regs.questionOf, indCons, IndOK] at hNa ⊢
  · simp
  · rw [eqsCons_iff _ _ hz]
    refine indEqs_iff hLM r _ _ a fun c e he => ?_
    rw [zero_add, fldAt_left hN (by
      rw [ha, hNa]
      exact off_add_le (nc := ncoef j d .aline) c.2 (show e + 1 < d + 1 by omega))]
  · simp

/-- **The indifference checks of the second answer**, read. -/
theorem indCons_iff_b (r : Role) (S : LIDT.CL.Ty) (x : Fin (D j) → Fq t ht) {a b : BitStr}
    {N Na : ℕ} (ha : a.length = Na) (hN : Na + b.length = N) :
    (∀ c ∈ indCons j d L hM hLM N Na r ((regs j).questionOf sel S x),
        Satisfies c (a ++ b ++ [true])) ↔
      IndOK t ht j d L hM hLM r b ((regs j).questionOf sel S x) := by
  have hz : (a ++ b).length = N := by rw [List.length_append, ha, hN]
  cases S <;> simp only [LIDT.CL.Regs.questionOf, indCons, IndOK]
  · simp
  · rw [eqsCons_iff _ _ hz]
    exact indEqs_iff hLM r _ _ b fun c e he => fldAt_right ha hN _
  · simp

end ReadInd

/-! ### The proof check -/

section ReadProof

variable {t ht j d L}

/-- **The equations the linear values enter**, read through the values `w` a point answer
carries. -/
theorem proofEqs_iff {N o : ℕ} (v : Fin N → ZMod 2) (w : Slot L → Fq t ht) (p : Fin L.m → Fq t ht)
    (hw : ∀ s, fldAt t ht N (o + idxO s * t) v = w s) :
    (∀ e ∈ proofEqs (t := t) (ht := ht) L N o (w .gO) p, e.1 v = e.2) ↔ PassesL w p := by
  simp only [proofEqs, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    List.mem_finRange, forall_const, List.not_mem_nil, IsEmpty.forall_iff,
    and_true, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, certLin_apply, hw, sub_eq_zero,
    Function.comp_apply]
  unfold PassesL SystemCheckV AssignCheckV
  simp only [Function.comp_apply, mul_sub, mul_add, Finset.mul_sum, mul_assoc]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨by linear_combination h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linear_combination h1, h2, h3⟩, h4⟩

theorem vals_take_of_readable {a : BitStr} {s : Slot L} (hs : s.readable = true) :
    vals t ht j d L (a.take (lenR t j d L (.oracle, .point))) s = vals t ht j d L a s := by
  simp only [vals, cw]
  exact elt_take (off_add_le (k := (rOf L .oracle).length) (idxO_lt_of_readable hs)
    (ncoef_pos j d .point))

theorem fldAt_vals_a {a b : BitStr} {N : ℕ} (ha : a.length = len t j d L (.oracle, .point))
    (hN : a.length + b.length = N) (s : Slot L) :
    fldAt t ht N (0 + idxO s * t) (Intro.bitVec N (a ++ b)) = vals t ht j d L a s := by
  have hle : idxO s * t + t ≤ a.length := by
    have := off_add_le (t := t) (k := (slotsOf L .oracle).length) (nc := 1) (e := 0)
      (idxO_lt s) Nat.one_pos
    rw [ha, len_eq]
    simpa [ncoef] using this
  rw [zero_add, fldAt_left hN hle]
  simp [vals, cw, ncoef]

theorem fldAt_vals_b {a b : BitStr} {N Na : ℕ} (ha : a.length = Na) (hN : Na + b.length = N)
    (s : Slot L) :
    fldAt t ht N (Na + idxO s * t) (Intro.bitVec N (a ++ b)) = vals t ht j d L b s := by
  rw [fldAt_right ha hN]
  simp [vals, cw, ncoef]

/-- **The proof check of the first answer**, read. -/
theorem proofCons_iff_a (T : MvPolynomial (Fin L.m) (Fq t ht)) (p : Fin (2 ^ j) → Fq t ht)
    {a b : BitStr} {N : ℕ} (ha : a.length = len t j d L (.oracle, .point))
    (hN : a.length + b.length = N) :
    (∀ c ∈ proofCons j d L hLM N 0 T p (a.take (lenR t j d L (.oracle, .point))),
        Satisfies c (a ++ b ++ [true])) ↔ PassesV T (vals t ht j d L a) (ptm L hLM p) := by
  have hz : (a ++ b).length = N := by rw [List.length_append, hN]
  rw [proofCons, List.forall_mem_append, guardCons_iff, decide_eq_true_eq, eqsCons_iff _ _ hz,
    passesV_iff, passesR_congr _ _ fun s hs => vals_take_of_readable hs,
    vals_take_of_readable rfl]
  exact and_congr_right fun _ => proofEqs_iff _ _ _ (fldAt_vals_a ha hN)

/-- **The proof check of the second answer**, read. -/
theorem proofCons_iff_b (T : MvPolynomial (Fin L.m) (Fq t ht)) (p : Fin (2 ^ j) → Fq t ht)
    {a b : BitStr} {N Na : ℕ} (ha : a.length = Na) (hN : Na + b.length = N) :
    (∀ c ∈ proofCons j d L hLM N Na T p (b.take (lenR t j d L (.oracle, .point))),
        Satisfies c (a ++ b ++ [true])) ↔ PassesV T (vals t ht j d L b) (ptm L hLM p) := by
  have hz : (a ++ b).length = N := by rw [List.length_append, ha, hN]
  rw [proofCons, List.forall_mem_append, guardCons_iff, decide_eq_true_eq, eqsCons_iff _ _ hz,
    passesV_iff, passesR_congr _ _ fun s hs => vals_take_of_readable hs,
    vals_take_of_readable rfl]
  exact and_congr_right fun _ => proofEqs_iff _ _ _ (fldAt_vals_b ha hN)

end ReadProof

/-! ### All the constraints -/

/-- **The constraints at a pair of typed questions, read**: for answers of their types' lengths,
they hold exactly when the four checks hold of the field elements the answers carry. -/
theorem cons_iff (u v : CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (rV + D j * t)))
    {a b : BitStr} (ha : a.length = len t j d L u.1) (hb : b.length = len t j d L v.1) :
    (∀ c ∈ cons t ht j d L rV sel hLM circ u v (a.take (lenR t j d L u.1))
        (b.take (lenR t j d L v.1)), Satisfies c (a ++ b ++ [true])) ↔
      ArPred t ht j d L rV sel hLM circ u v a b := by
  obtain ⟨⟨r1, S1⟩, y1⟩ := u
  obtain ⟨⟨r2, S2⟩, y2⟩ := v
  have hla : (a.take (lenR t j d L (r1, S1))).length = lenR t j d L (r1, S1) := by
    rw [List.length_take, ha]
    exact min_eq_left (lenR_le_len t j d L _)
  have hlb : (b.take (lenR t j d L (r2, S2))).length = lenR t j d L (r2, S2) := by
    rw [List.length_take, hb]
    exact min_eq_left (lenR_le_len t j d L _)
  have hN : a.length + b.length = len t j d L (r1, S1) + len t j d L (r2, S2) := by rw [ha, hb]
  have hN' : len t j d L (r1, S1) + b.length = len t j d L (r1, S1) + len t j d L (r2, S2) := by
    rw [hb]
  rw [cons, if_pos ⟨hla, hlb⟩]
  simp only [List.forall_mem_append, and_assoc, ArPred, ldQ]
  refine Iff.and ?_ (Iff.and ?_ (Iff.and ?_ (Iff.and ?_ (Iff.and ?_ ?_))))
  · -- the low-degree checks
    by_cases h : r1 = r2
    · subst h
      rw [if_pos rfl, ldCons_iff sel r1 S1 S2 _ _ ha hb]
      exact ⟨fun h r h1 _ => h1 ▸ h, fun h => h r1 rfl rfl⟩
    · rw [if_neg h]
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_iff]
      intro r h1 h2
      exact absurd (h1.trans h2.symm) h
  · -- the consistency checks
    by_cases h : S1 = S2
    · subst h
      rw [if_pos rfl, consCons_iff S1 r1 r2 ha hb]
      exact ⟨fun h _ => h, fun h => h rfl⟩
    · rw [if_neg h]
      simp [h]
  · exact indCons_iff_a sel hLM r1 S1 _ ha hN
  · exact indCons_iff_b sel hLM r2 S2 _ ha hN'
  · -- the proof check of the first answer
    by_cases h : (r1, S1) = (Role.oracle, LIDT.CL.Ty.point)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [if_pos rfl]
      exact ⟨fun h' _ => (proofCons_iff_a hLM _ _ ha hN).1 h',
        fun h' => (proofCons_iff_a hLM _ _ ha hN).2 (h' rfl)⟩
    · rw [if_neg h]
      simp [h]
  · -- the proof check of the second answer
    by_cases h : (r2, S2) = (Role.oracle, LIDT.CL.Ty.point)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [if_pos rfl]
      exact ⟨fun h' _ => (proofCons_iff_b hLM _ _ ha hN').1 h',
        fun h' => (proofCons_iff_b hLM _ _ ha hN').2 (h' rfl)⟩
    · rw [if_neg h]
      simp [h]

/-- **Typed acceptance, read**: the typed tailored data accepts two answers exactly when they have
their types' lengths and the four checks hold of the field elements they carry. -/
theorem accepts_iff (u v : CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (rV + D j * t)))
    (a b : BitStr) :
    (tdata t ht j d L rV sel hLM circ).Accepts u v a b ↔
      a.length = len t j d L u.1 ∧ b.length = len t j d L v.1 ∧
        ArPred t ht j d L rV sel hLM circ u v a b := by
  unfold TypedData.Accepts
  change (a.length = len t j d L u.1 ∧ b.length = len t j d L v.1 ∧ _) ↔ _
  constructor
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha, hb, (cons_iff t ht j d L rV sel hLM circ u v ha hb).1 h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha, hb, (cons_iff t ht j d L rV sel hLM circ u v ha hb).2 h⟩

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.AnswerReduction.TypedGame -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The typed answer-reduced game

Piece AR-3c of `planning/answer-reduction.md`, concluded: the game of the typed answer-reduced
verifier `V̂^ar` at one index, in the vocabulary the detyping compiler consumes
(`MIPRE.CL.Detyping.typedGame`), with bit-string answers.

* The types are `Role × PcpTy`, on the complete type graph with loops (`graph`), as for the
  oracularized verifier.
* The CL functions are the binary family `cl` of `MIPRE/Background/AnswerReduction/Family`, the
  same for both players.
* The predicate (`typedPred`) parses both answers by their types (`parse`), rejects a failed
  parse, and otherwise decides by the answer-reduced predicate `accepts` on the decoded questions
  (`decodeQ`: the type, the oracle half, and the PCP half read back over `F_q`).
* The game check (`gameCheck`) runs the PCP verifier of a `SAT.PcpDecider` on the input verifier's
  question pair, read off the oracle half by the input sampler's two CL functions, and the view
  `(z, α)` in the `k`-bit representation the PCP reads.

`accepts_of_typedPred` and `typedPred_enc` are the two directions AR-4 and AR-5 need: acceptance of
the bit-string predicate is acceptance of `accepts` after the parse, and `accepts` on answers of
the right format is acceptance of their honest encodings.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL SAT Pcp Cost

/-- The types of the answer-reduced verifier. -/
abbrev ArTy := Role × PcpTy

/-- The complete type graph on the answer-reduced types, loops included. -/
def graph : ArTy → ArTy → Prop := fun _ _ => True

instance : DecidableRel graph := fun _ _ => isTrue trivial

theorem mem_graph_edges (p : ArTy × ArTy) : p ∈ CL.Graph.edges graph := by
  simp only [CL.Graph.edges, Finset.mem_filter]
  exact ⟨by simp, trivial⟩

instance : Nonempty LIDT.CL.Ty := ⟨.point⟩

-- The kernel unfolds the `Finset.univ` of the 54 types while checking this; the default depth
-- does not suffice.
set_option maxRecDepth 10000 in
theorem graph_nonempty : (CL.Graph.edges graph).Nonempty :=
  ⟨Classical.arbitrary _, mem_graph_edges _⟩

variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k)

/-- The field of the PCP with its `k`-bit representation. -/
abbrev fld : BinField P.k := shoupBinField P.k hk

/-- A typed question of the answer-reduced verifier, decoded: the type, the oracle half and the
PCP half. -/
def decodeQ (p : Detyping.Question ArTy (Fin (dim V n P))) :
    Q P (Fq P hk) (Fin (V.sampler.dim n) → 𝔽₂) :=
  (p.1, oraclePart V n P p.2, pcpPart V n P hk p.2)

/-- **The game check**: the PCP verifier of `PD`, with the input decider `D` and the parameters
`(n, T, Q, σ)`, on the input question pair read off the oracle half and the view `(z, α)`. -/
def gameCheck (PD : PcpDecider) (D : Prog) (T Qn σ : ℕ) (x : Fin (V.sampler.dim n) → 𝔽₂)
    (z : Fin P.m' → Fq P hk) (α : Fin (P.m' + 6) → Fq P hk) : Bool :=
  PD.verify (pcpInput D n T Qn σ (toBits ((V.sampler.cl n .alice).eval x))
    (toBits ((V.sampler.cl n .bob).eval x)) ((fld P hk).vecBits z) ((fld P hk).vecBits α))

variable [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')
  (check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) →
    Bool)

/-- **The typed answer-reduced predicate** on bit-string answers of length at most `B`. -/
def typedPred (B : ℕ) (p q : Detyping.Question ArTy (Fin (dim V n P)))
    (a b : Verifier.Answers B) : Bool :=
  match parse (fld P hk) p.1.2 a.1, parse (fld P hk) q.1.2 b.1 with
  | some u, some v => accepts S S' check (decodeQ V n P hk p) (decodeQ V n P hk q) u v
  | _, _ => false

/-- **The typed answer-reduced game** at index `n`, with answers of length at most `B`. -/
def typedGame (B : ℕ) :=
  Detyping.typedGame graph graph_nonempty (fun _ => cl V n P hk S S')
    (typedPred V n P hk S S' check B)

/-- Acceptance of the bit-string predicate is acceptance of `accepts` after the parse. -/
theorem accepts_of_typedPred {B : ℕ} {p q : Detyping.Question ArTy (Fin (dim V n P))}
    {a b : Verifier.Answers B} (h : typedPred V n P hk S S' check B p q a b = true) :
    ∃ u v, parse (fld P hk) p.1.2 a.1 = some u ∧ parse (fld P hk) q.1.2 b.1 = some v ∧
      accepts S S' check (decodeQ V n P hk p) (decodeQ V n P hk q) u v = true := by
  unfold typedPred at h
  split at h
  · rename_i u v hu hv
    exact ⟨u, v, hu, hv, h⟩
  · cases h

theorem ansFmt_of_accepts {X : Type*}
    {check' : X → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) → Bool}
    {p q : AnswerReduction.Q P (Fq P hk) X} {u v : Ans P (Fq P hk)}
    (h : accepts S S' check' p q u v = true) :
    ansFmt p.1.2 u = true ∧ ansFmt q.1.2 v = true := by
  simp only [accepts, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2⟩

/-- `accepts` on two answers is acceptance of their honest encodings. -/
theorem typedPred_enc {B : ℕ} {p q : Detyping.Question ArTy (Fin (dim V n P))}
    {u v : Ans P (Fq P hk)}
    (h : accepts S S' check (decodeQ V n P hk p) (decodeQ V n P hk q) u v = true)
    (hu : (enc (fld P hk) u).length ≤ B) (hv : (enc (fld P hk) v).length ≤ B) :
    typedPred V n P hk S S' check B p q ⟨enc (fld P hk) u, hu⟩ ⟨enc (fld P hk) v, hv⟩
      = true := by
  obtain ⟨hfu, hfv⟩ := ansFmt_of_accepts P hk S S' h
  have hfu' : ansFmt p.1.2 u = true := hfu
  have hfv' : ansFmt q.1.2 v = true := hfv
  simp only [typedPred]
  rw [parse_enc (fld P hk) hfu', parse_enc (fld P hk) hfv']
  exact h

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.SoundIsolate -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Soundness of answer reduction: the per-seed low-degree games

Piece AR-5b of `planning/answer-reduction.md` (`claim:ar-3`, `claim:ar-4`, `def:ar-seed-index`).
A strategy for the typed answer-reduced game, restricted to one copy of the low-degree test at a
role pair where that copy is tested and to one seed of the input sampler, is a strategy for the
seeded CL test of the copy's parameters (`copyStrategy`): its question maps a CL question to the
typed question whose PCP half the copy's presentation computes (`Regs.embedQ`) and whose oracle
half the seed's role family gives, and its answers are parsed and read as answers of the copy's
test. The seeds are indexed by the full seed of the input sampler, as the blueprint's
`def:ar-seed-index` asks.

The per-seed failures average to at most a constant times the typed failure
(`sum_one_sub_value_copyStrategy_le`): the copy's nine type pairs are a fixed fraction of the
typed game's, and the copy's registers of a uniform PCP vector carry a uniform sample
(`Regs.sum_sampleOf`).

The strategies are projective strategies in a bipartite model (`BipartiteModel.ProjStrat`), as in
every file of the soundness chain, so that the analysis holds in the tensor-product and in the
commuting-operator model alike (Phase 3 of `planning/mipco-track.md`); a per-seed strategy is the
typed strategy played through maps (`BipartiteModel.ProjStrat.adapt`), and so is projective in
the same model.
-/

noncomputable section

namespace MIPRE.LIDT.CL

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d ldc : ℕ} [NeZero m]
  (hm : m ∣ Fintype.card F)

/-- The seeded test's distribution is the push-forward of the uniform sample. -/
theorem clGame_μ (x y : Question F m) :
    (clGame (d := d) (ldc := ldc) hm).μ x y =
      SampledGame.dist (fun sm : Sample F m => sm.question hm sm.tyA)
        (fun sm : Sample F m => sm.question hm sm.tyB) x y := by
  simp only [clGame, SampledGame.dist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sm _ => ?_
  congr 1
  split_ifs <;> rfl

omit [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
/-- **The seeded test's failure is the average failure over samples.** -/
theorem one_sub_value_clGame (T : M.ProjStrat (clGame (d := d) (ldc := ldc) hm)) :
    1 - T.value = (∑ sm : Sample F m, T.failAt (sm.question hm sm.tyA) (sm.question hm sm.tyB))
      / Fintype.card (Sample F m) := by
  rw [T.one_sub_value_eq_sum_failAt]
  simp_rw [clGame_μ]
  exact SampledGame.sum_dist_mul _ _ T.failAt

end MIPRE.LIDT.CL

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.CL.CLFun MIPRE.LIDT SAT Pcp Cost

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k)

/-- The bits of a vector of `V^pcp`, in the numbering of a question's PCP half. -/
def pcpBits (w : Coord P → Fq P hk) : Fin (Pcp.pcpDim P * P.k) → 𝔽₂ :=
  reindexEquiv (Pcp.bitIndex P P.k) (downsizeEquiv (basis P hk) w)

theorem pcpPart_append (x : Fin (V.sampler.dim n) → 𝔽₂) (w : Coord P → Fq P hk) :
    pcpPart V n P hk (Fin.append x (pcpBits P hk w)) = w := by
  simp [pcpPart, pcpBits, rightPart_append]

theorem oraclePart_append (x : Fin (V.sampler.dim n) → 𝔽₂) (w : Coord P → Fq P hk) :
    oraclePart V n P (Fin.append x (pcpBits P hk w)) = x := by
  simp [oraclePart, leftPart_append]

variable [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')
  (check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) →
    Bool) (B : ℕ)

/-- **The typed question of a CL question** of copy `i ≤ 5`, at role `r` and oracle half `x`. -/
def arQ1 (r : Role) (i : Fin 5) (x : Fin (V.sampler.dim n) → 𝔽₂)
    (q : LIDT.CL.Question (Fq P hk) P.m) : Detyping.Question ArTy (Fin (dim V n P)) :=
  ((r, (i.castSucc, q.ty)), Fin.append x (pcpBits P hk ((regs P i).embedQ S q)))

/-- **An answer read as an answer of copy `i`'s test**: parsed at the question's type, then read by
`ans1`; a failed parse reads as the zero point answer. -/
def readAns1 (i : Fin 5) (q : LIDT.CL.Question (Fq P hk) P.m) (a : Verifier.Answers B) :
    LIDT.CL.Answer (Fq P hk) P.m dPcp 1 :=
  ans1 ((parse (fld P hk) (i.castSucc, q.ty) a.1).getD (.inl (.values 0)))

/-- **The per-seed low-degree strategy** of copy `i ≤ 5` at role `r` and oracle half `y`: the
typed strategy played through `arQ1` and `readAns1`, both players at role `r`. At the seed `x₀` of
the input sampler the oracle half is `(roleFamily L r).eval x₀`: the seed itself for an oracle,
the original player's question for an isolated player, whose measurements see nothing else. -/
def copyStrategy (T : M.ProjStrat (typedGame V n P hk S S' check B)) (r : Role)
    (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.ProjStrat (LIDT.CL.clGame (d := dPcp) (ldc := 1) hm) :=
  T.adapt _ (arQ1 V n P hk S r i y) (arQ1 V n P hk S r i y) (readAns1 P hk B i)
    (readAns1 P hk B i)

/-- **The per-seed strategy loses no acceptance**: on the question pair of a sample of the copy's
test, an answer pair the typed predicate accepts at the corresponding typed questions is read as
one the copy's test accepts, at a role pair where the copy is tested. -/
theorem copy_accepts {r : Role} {i : Fin 5} (hr : LDStep r i) (x₀ : Fin (V.sampler.dim n) → 𝔽₂)
    (sm : LIDT.CL.Sample (Fq P hk) P.m) {a b : Verifier.Answers B}
    (h : typedPred V n P hk S S' check B (arQ1 V n P hk S r i x₀ (sm.question hm sm.tyA))
      (arQ1 V n P hk S r i x₀ (sm.question hm sm.tyB)) a b = true) :
    LIDT.CL.accepts hm (sm.question hm sm.tyA) (sm.question hm sm.tyB) (readAns1 P hk B i
      (sm.question hm sm.tyA) a) (readAns1 P hk B i (sm.question hm sm.tyB) b) = true := by
  obtain ⟨u, v, hu, hv, hacc⟩ := accepts_of_typedPred V n P hk S S' check h
  have hu' : parse (fld P hk) (i.castSucc, (sm.question hm sm.tyA).ty) a.1 = some u := hu
  have hv' : parse (fld P hk) (i.castSucc, (sm.question hm sm.tyB).ty) b.1 = some v := hv
  simp only [readAns1, hu', hv', Option.getD_some]
  simp only [decodeQ, arQ1, oraclePart_append, pcpPart_append] at hacc
  have hc := cl_accepts_of_accepts S S' check hr _ _ hacc
  simp only [q1, LIDT.CL.Sample.question_ty] at hc
  rw [LIDT.CL.Regs.sampleOf_embedQ, LIDT.CL.Regs.sampleOf_embedQ] at hc
  exact hc

/-- `T`'s failure at the typed question pair of sample `sm` at oracle half `y`. -/
def copyFail (T : M.ProjStrat (typedGame V n P hk S S' check B)) (r : Role) (i : Fin 5)
    (y : Fin (V.sampler.dim n) → 𝔽₂) (sm : LIDT.CL.Sample (Fq P hk) P.m) : ℝ :=
  T.failAt (arQ1 V n P hk S r i y (sm.question hm sm.tyA))
    (arQ1 V n P hk S r i y (sm.question hm sm.tyB))

/-- **The per-seed failure** is at most the average of `T`'s failures at the typed questions of
the copy's samples. -/
theorem one_sub_value_copyStrategy_le (T : M.ProjStrat (typedGame V n P hk S S' check B))
    {r : Role} {i : Fin 5} (hr : LDStep r i) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    1 - (copyStrategy V n P hk S S' check B T r i y).value
      ≤ (∑ sm, copyFail V n P hk S S' check B T r i y sm)
        / Fintype.card (LIDT.CL.Sample (Fq P hk) P.m) := by
  rw [LIDT.CL.one_sub_value_clGame]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun sm _ => ?_) (by positivity)
  exact BipartiteModel.ProjStrat.failAt_adapt_le T _ _ _ _ _ _ _
    fun a b h => copy_accepts V n P hk S S' check B hr _ sm h

omit [NeZero P.m] in
/-- The bits of a vector of `V^pcp`, as an equivalence. -/
def pcpBitsEquiv : (Coord P → Fq P hk) ≃ (Fin (Pcp.pcpDim P * P.k) → 𝔽₂) :=
  ((downsizeEquiv (basis P hk)).trans (reindexEquiv (Pcp.bitIndex P P.k))).toEquiv

/-- **The typed question of copy `i` at type `τ`**, on the vector whose oracle half is `x` and whose
PCP half is `w`: the typed question `arQ1` of the sample copy `i`'s registers carry. -/
theorem cl_eval_append (r : Role) (i : Fin 5) (τ : LIDT.CL.Ty) (x : Fin (V.sampler.dim n) → 𝔽₂)
    (w : Coord P → Fq P hk) :
    (((r, (i.castSucc, τ)) : ArTy), (cl V n P hk S S' (r, (i.castSucc, τ))).eval
      (Fin.append x (pcpBits P hk w)))
      = arQ1 V n P hk S r i ((roleFamily (V.sampler.cl n) r).eval x)
        (((regs P i).sampleOf S τ w).question hm τ) := by
  rw [arQ1, LIDT.CL.Sample.question_ty, eval_cl, leftPart_append, rightPart_append, pcpBits,
    pcpCl_eval, pres_lt S S' w τ (by simp), ← LIDT.CL.Regs.pres_eval]
  rfl

/-- `T`'s failure at the typed question pair of the type pair `uv`, on the vector whose oracle half
is `x` and whose PCP half is `w`. -/
def edgeFail (T : M.ProjStrat (typedGame V n P hk S S' check B)) (uv : ArTy × ArTy)
    (x : Fin (V.sampler.dim n) → 𝔽₂) (w : Coord P → Fq P hk) : ℝ :=
  T.failAt (uv.1, (cl V n P hk S S' uv.1).eval (Fin.append x (pcpBits P hk w)))
    (uv.2, (cl V n P hk S S' uv.2).eval (Fin.append x (pcpBits P hk w)))

set_option maxRecDepth 10000 in
/-- **Any set of type pairs inside the typed failure**: the failures at an injective family of type
pairs, summed over the oracle halves and the PCP vectors, add up to at most the number of type
pairs times the number of vectors times the typed game's failure. -/
theorem sum_edges_le (T : M.ProjStrat (typedGame V n P hk S S' check B)) {ι : Type*}
    [Fintype ι] (e : ι → ArTy × ArTy) (he : Function.Injective e) :
    ∑ j, ∑ x, ∑ w, edgeFail V n P hk S S' check B T (e j) x w
      ≤ (Fintype.card (ArTy × ArTy) * Fintype.card (Fin (dim V n P) → 𝔽₂)) * (1 - T.value) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card (ArTy × ArTy) * Fintype.card (Fin (dim V n P) → 𝔽₂) := by
    positivity
  set f : ArTy × ArTy → (Fin (dim V n P) → 𝔽₂) → ℝ := fun uv z =>
    T.failAt (uv.1, (cl V n P hk S S' uv.1).eval z) (uv.2, (cl V n P hk S S' uv.2).eval z)
  have hT : 1 - T.value = (∑ uv ∈ Graph.edges graph, ∑ z, f uv z) /
      ((Graph.edges graph).card * Fintype.card (Fin (dim V n P) → 𝔽₂)) :=
    Detyping.typed_failure_povm M graph graph_nonempty (fun _ => cl V n P hk S S')
      (typedPred V n P hk S S' check B) T.PA T.PB
  have hE : Graph.edges graph = Finset.univ := Finset.eq_univ_of_forall mem_graph_edges
  rw [hE, Finset.card_univ] at hT
  rw [hT, mul_div_cancel₀ _ hpos.ne']
  have hsplit : ∀ uv, ∑ z, f uv z = ∑ x, ∑ w, edgeFail V n P hk S S' check B T uv x w := by
    intro uv
    rw [← (Fin.appendEquiv _ _).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (pcpBitsEquiv P hk).sum_comp]
    rfl
  calc ∑ j, ∑ x, ∑ w, edgeFail V n P hk S S' check B T (e j) x w
      = ∑ uv ∈ Finset.univ.image e, ∑ z, f uv z := by
        rw [Finset.sum_image fun x _ y _ h => he h]
        exact Finset.sum_congr rfl fun j _ => (hsplit (e j)).symm
    _ ≤ ∑ uv, ∑ z, f uv z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun uv _ _ => Finset.sum_nonneg fun z _ => T.failAt_nonneg _ _

/-- **The copy's edges inside the typed failure**: the nine type pairs of copy `i` at role `r`,
summed over the seeds and the samples, weigh at most the typed game's failure. -/
theorem sum_copyFail_le (T : M.ProjStrat (typedGame V n P hk S S' check B)) (r : Role)
    (i : Fin 5) :
    (Fintype.card (Fq P hk) ^ (Fintype.card (Coord P) - (2 * P.m + 1)) : ℝ) *
        ∑ x₀, ∑ sm,
          copyFail V n P hk S S' check B T r i ((roleFamily (V.sampler.cl n) r).eval x₀) sm
      ≤ (Fintype.card (ArTy × ArTy) * Fintype.card (Fin (dim V n P) → 𝔽₂)) * (1 - T.value) := by
  -- the nine type pairs of the copy
  let e : LIDT.CL.Ty × LIDT.CL.Ty → ArTy × ArTy := fun ab => ((r, (i.castSucc, ab.1)),
    (r, (i.castSucc, ab.2)))
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [e, Prod.mk.injEq, true_and] at h
    rw [h.1, h.2]
  refine le_trans (le_of_eq ?_) (sum_edges_le V n P hk S S' check B T e he)
  rw [Finset.mul_sum]
  simp_rw [← Nat.cast_pow, ← nsmul_eq_mul]
  simp_rw [← LIDT.CL.Regs.sum_sampleOf_retype (regs P i) S]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  have hq : ((regs P i).sampleOf S a w).question hm b
      = ((regs P i).sampleOf S b w).question hm b :=
    (LIDT.CL.Sample.question_retype hm _ b b b).symm
  simp only [edgeFail, e, copyFail]
  rw [cl_eval_append, cl_eval_append, ← hq, LIDT.CL.Sample.question_retype,
    LIDT.CL.Sample.question_retype]
  rfl

theorem card_arTy_sq : Fintype.card (ArTy × ArTy) = 2916 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  rfl

/-- **The per-seed failures average to at most `324` times the typed failure**, at a role pair
where copy `i` is tested: the copy's nine type pairs are `9 / 54^2 = 1 / 324` of the typed game's
edges, and on them the copy's registers of a uniform vector carry a uniform sample. -/
theorem sum_one_sub_value_copyStrategy_le
    (T : M.ProjStrat (typedGame V n P hk S S' check B)) {r : Role} {i : Fin 5}
    (hr : LDStep r i) :
    ∑ x₀, (1 - (copyStrategy V n P hk S S' check B T r i
        ((roleFamily (V.sampler.cl n) r).eval x₀)).value)
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * (324 * (1 - T.value)) := by
  set K : ℝ := (Fintype.card (Fq P hk) : ℝ) ^ (Fintype.card (Coord P) - (2 * P.m + 1))
  set Sc : ℝ := (Fintype.card (LIDT.CL.Sample (Fq P hk) P.m) : ℝ)
  set Xc : ℝ := (Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) : ℝ)
  set Wc : ℝ := (Fintype.card (Coord P → Fq P hk) : ℝ)
  have hK : 9 * Wc = K * Sc := by
    have h := LIDT.CL.Regs.sum_sampleOf_retype (regs P i) S (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
    have h9 : Fintype.card LIDT.CL.Ty = 3 := rfl
    rw [h9] at h
    simp only [Wc, K, Sc]
    exact_mod_cast (by rw [← h]; ring : 9 * Fintype.card (Coord P → Fq P hk) = _)
  have hZ : (Fintype.card (Fin (dim V n P) → 𝔽₂) : ℝ) = Xc * Wc := by
    rw [← Fintype.card_congr (Fin.appendEquiv _ _), Fintype.card_prod,
      Fintype.card_congr (pcpBitsEquiv P hk).symm]
    push_cast
    rfl
  have hKpos : 0 < K := by positivity
  have hSpos : 0 < Sc := by
    simp only [Sc]
    exact_mod_cast Fintype.card_pos_iff.mpr
      ⟨(⟨.point, .point, 0, 0, 0⟩ : LIDT.CL.Sample (Fq P hk) P.m)⟩
  have h2 := sum_copyFail_le V n P hk S S' check B T r i
  rw [card_arTy_sq, hZ] at h2
  set L := roleFamily (V.sampler.cl n) r
  calc ∑ x₀, (1 - (copyStrategy V n P hk S S' check B T r i (L.eval x₀)).value)
      ≤ ∑ x₀, (∑ sm, copyFail V n P hk S S' check B T r i (L.eval x₀) sm) / Sc :=
        Finset.sum_le_sum fun x₀ _ => one_sub_value_copyStrategy_le V n P hk S S' check B T hr _
    _ = (∑ x₀, ∑ sm, copyFail V n P hk S S' check B T r i (L.eval x₀) sm) / Sc := by
        rw [Finset.sum_div]
    _ ≤ Xc * (324 * (1 - T.value)) := by
        rw [div_le_iff₀ hSpos]
        refine le_of_mul_le_mul_left ?_ hKpos
        refine h2.trans (le_of_eq ?_)
        push_cast
        linear_combination (324 * Xc * (1 - T.value)) * hK

/-! ## The sixth copy -/

/-- **The typed question of a CL question** of the sixth copy, at role `r` and oracle half `x`. -/
def arQ6 (r : Role) (x : Fin (V.sampler.dim n) → 𝔽₂) (q : LIDT.CL.Question (Fq P hk) P.m') :
    Detyping.Question ArTy (Fin (dim V n P)) :=
  ((r, ((5 : Fin 6), q.ty)), Fin.append x (pcpBits P hk ((regs6 P).embedQ S' q)))

/-- **An answer read as an answer of the sixth copy's test**: parsed at the question's type, then
read by `ans6`. -/
def readAns6 (q : LIDT.CL.Question (Fq P hk) P.m') (a : Verifier.Answers B) :
    LIDT.CL.Answer (Fq P hk) P.m' dPcp (P.m' + 6) :=
  ans6 ((parse (fld P hk) ((5 : Fin 6), q.ty) a.1).getD (.inr (.values 0)))

/-- **The per-seed simultaneous low-degree strategy** of the sixth copy at oracle half `y`: the
typed strategy played through `arQ6` and `readAns6`, both players oracles. -/
def copyStrategy6 (T : M.ProjStrat (typedGame V n P hk S S' check B))
    (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.ProjStrat (LIDT.CL.clGame (d := dPcp) (ldc := P.m' + 6) hm') :=
  T.adapt _ (arQ6 V n P hk S' .oracle y) (arQ6 V n P hk S' .oracle y) (readAns6 P hk B)
    (readAns6 P hk B)

/-- **The sixth copy's per-seed strategy loses no acceptance.** -/
theorem copy6_accepts (x₀ : Fin (V.sampler.dim n) → 𝔽₂) (sm : LIDT.CL.Sample (Fq P hk) P.m')
    {a b : Verifier.Answers B}
    (h : typedPred V n P hk S S' check B (arQ6 V n P hk S' .oracle x₀ (sm.question hm' sm.tyA))
      (arQ6 V n P hk S' .oracle x₀ (sm.question hm' sm.tyB)) a b = true) :
    LIDT.CL.accepts hm' (sm.question hm' sm.tyA) (sm.question hm' sm.tyB)
      (readAns6 P hk B (sm.question hm' sm.tyA) a)
      (readAns6 P hk B (sm.question hm' sm.tyB) b) = true := by
  obtain ⟨u, v, hu, hv, hacc⟩ := accepts_of_typedPred V n P hk S S' check h
  have hu' : parse (fld P hk) ((5 : Fin 6), (sm.question hm' sm.tyA).ty) a.1 = some u := hu
  have hv' : parse (fld P hk) ((5 : Fin 6), (sm.question hm' sm.tyB).ty) b.1 = some v := hv
  simp only [readAns6, hu', hv', Option.getD_some]
  simp only [decodeQ, arQ6, oraclePart_append, pcpPart_append] at hacc
  have hc := cl_accepts_of_accepts6 S S' check (i := 5) rfl _ _ hacc
  simp only [q6, LIDT.CL.Sample.question_ty] at hc
  rw [LIDT.CL.Regs.sampleOf_embedQ, LIDT.CL.Regs.sampleOf_embedQ] at hc
  exact hc

/-- `T`'s failure at the typed question pair of sample `sm` of the sixth copy at oracle half `y`. -/
def copyFail6 (T : M.ProjStrat (typedGame V n P hk S S' check B))
    (y : Fin (V.sampler.dim n) → 𝔽₂) (sm : LIDT.CL.Sample (Fq P hk) P.m') : ℝ :=
  T.failAt (arQ6 V n P hk S' .oracle y (sm.question hm' sm.tyA))
    (arQ6 V n P hk S' .oracle y (sm.question hm' sm.tyB))

/-- **The sixth copy's per-seed failure** is at most the average of `T`'s failures at the typed
questions of the copy's samples. -/
theorem one_sub_value_copyStrategy6_le
    (T : M.ProjStrat (typedGame V n P hk S S' check B))
    (y : Fin (V.sampler.dim n) → 𝔽₂) :
    1 - (copyStrategy6 V n P hk S S' check B T y).value
      ≤ (∑ sm, copyFail6 V n P hk S S' check B T y sm)
        / Fintype.card (LIDT.CL.Sample (Fq P hk) P.m') := by
  rw [LIDT.CL.one_sub_value_clGame]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun sm _ => ?_) (by positivity)
  exact BipartiteModel.ProjStrat.failAt_adapt_le T _ _ _ _ _ _ _
    fun a b h => copy6_accepts V n P hk S S' check B _ sm h

/-- **The typed question of the sixth copy at type `τ`**, on the vector whose oracle half is `x` and
whose PCP half is `w`. -/
theorem cl_eval_append6 (r : Role) (τ : LIDT.CL.Ty) (x : Fin (V.sampler.dim n) → 𝔽₂)
    (w : Coord P → Fq P hk) :
    (((r, ((5 : Fin 6), τ)) : ArTy), (cl V n P hk S S' (r, ((5 : Fin 6), τ))).eval
      (Fin.append x (pcpBits P hk w)))
      = arQ6 V n P hk S' r ((roleFamily (V.sampler.cl n) r).eval x)
        (((regs6 P).sampleOf S' τ w).question hm' τ) := by
  rw [arQ6, LIDT.CL.Sample.question_ty, eval_cl, leftPart_append, rightPart_append, pcpBits,
    pcpCl_eval, pres_six S S' w τ (by rfl), ← LIDT.CL.Regs.pres_eval]
  rfl

/-- **The sixth copy's edges inside the typed failure.** -/
theorem sum_copyFail6_le (T : M.ProjStrat (typedGame V n P hk S S' check B)) :
    (Fintype.card (Fq P hk) ^ (Fintype.card (Coord P) - (2 * P.m' + 1)) : ℝ) *
        ∑ x₀, ∑ sm,
          copyFail6 V n P hk S S' check B T ((roleFamily (V.sampler.cl n) .oracle).eval x₀) sm
      ≤ (Fintype.card (ArTy × ArTy) * Fintype.card (Fin (dim V n P) → 𝔽₂)) * (1 - T.value) := by
  let e : LIDT.CL.Ty × LIDT.CL.Ty → ArTy × ArTy := fun ab => ((.oracle, ((5 : Fin 6), ab.1)),
    (.oracle, ((5 : Fin 6), ab.2)))
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [e, Prod.mk.injEq, true_and] at h
    rw [h.1, h.2]
  refine le_trans (le_of_eq ?_) (sum_edges_le V n P hk S S' check B T e he)
  rw [Finset.mul_sum]
  simp_rw [← Nat.cast_pow, ← nsmul_eq_mul]
  simp_rw [← LIDT.CL.Regs.sum_sampleOf_retype (regs6 P) S']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  have hq : ((regs6 P).sampleOf S' a w).question hm' b
      = ((regs6 P).sampleOf S' b w).question hm' b :=
    (LIDT.CL.Sample.question_retype hm' _ b b b).symm
  simp only [edgeFail, e, copyFail6]
  rw [cl_eval_append6, cl_eval_append6, ← hq, LIDT.CL.Sample.question_retype,
    LIDT.CL.Sample.question_retype]
  rfl

/-- **The sixth copy's per-seed failures average to at most `324` times the typed failure.** -/
theorem sum_one_sub_value_copyStrategy6_le
    (T : M.ProjStrat (typedGame V n P hk S S' check B)) :
    ∑ x₀, (1 - (copyStrategy6 V n P hk S S' check B T
        ((roleFamily (V.sampler.cl n) .oracle).eval x₀)).value)
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * (324 * (1 - T.value)) := by
  set K : ℝ := (Fintype.card (Fq P hk) : ℝ) ^ (Fintype.card (Coord P) - (2 * P.m' + 1))
  set Sc : ℝ := (Fintype.card (LIDT.CL.Sample (Fq P hk) P.m') : ℝ)
  set Xc : ℝ := (Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) : ℝ)
  set Wc : ℝ := (Fintype.card (Coord P → Fq P hk) : ℝ)
  have hK : 9 * Wc = K * Sc := by
    have h := LIDT.CL.Regs.sum_sampleOf_retype (regs6 P) S' (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
    have h9 : Fintype.card LIDT.CL.Ty = 3 := rfl
    rw [h9] at h
    simp only [Wc, K, Sc]
    exact_mod_cast (by rw [← h]; ring : 9 * Fintype.card (Coord P → Fq P hk) = _)
  have hZ : (Fintype.card (Fin (dim V n P) → 𝔽₂) : ℝ) = Xc * Wc := by
    rw [← Fintype.card_congr (Fin.appendEquiv _ _), Fintype.card_prod,
      Fintype.card_congr (pcpBitsEquiv P hk).symm]
    push_cast
    rfl
  have hKpos : 0 < K := by positivity
  have hSpos : 0 < Sc := by
    simp only [Sc]
    exact_mod_cast Fintype.card_pos_iff.mpr
      ⟨(⟨.point, .point, 0, 0, 0⟩ : LIDT.CL.Sample (Fq P hk) P.m')⟩
  have h2 := sum_copyFail6_le V n P hk S S' check B T
  rw [card_arTy_sq, hZ] at h2
  set L := roleFamily (V.sampler.cl n) .oracle
  calc ∑ x₀, (1 - (copyStrategy6 V n P hk S S' check B T (L.eval x₀)).value)
      ≤ ∑ x₀, (∑ sm, copyFail6 V n P hk S S' check B T (L.eval x₀) sm) / Sc :=
        Finset.sum_le_sum fun x₀ _ => one_sub_value_copyStrategy6_le V n P hk S S' check B T _
    _ = (∑ x₀, ∑ sm, copyFail6 V n P hk S S' check B T (L.eval x₀) sm) / Sc := by
        rw [Finset.sum_div]
    _ ≤ Xc * (324 * (1 - T.value)) := by
        rw [div_le_iff₀ hSpos]
        refine le_of_mul_le_mul_left ?_ hKpos
        refine h2.trans (le_of_eq ?_)
        push_cast
        linear_combination (324 * Xc * (1 - T.value)) * hK

end MIPRE.AnswerReduction

end

end


