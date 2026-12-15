-- Prove2me | Definitions.hex_05.hex_85.Def_NCTBatch106
-- name    : NCTBatch106
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:27:20.467992+00:00
-- url     : https://prove2.me/theorems/05852cce-b41d-5859-b9b8-6a0350e070a7
-- title:
--   Short answers, projective dilations and circuit padding
-- statement:
--   A short answer can be recovered from its vector of bits. Projective dilation transports the answer measurements to a larger space. Circuit padding fixes the number of gates without changing the computed predicate.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/CL/DetypingModel.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.AnswerVec, MIPRE.Foundations.StrategyDilation, MIPRE.Foundations.SAT.PcpFormat, MIPRE.Foundations.CL.DetypingGame, MIPRE.Foundations.CL.DetypingProgFinite.

import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_6e.hex_54.Def_NCTBatch083
import Definitions.hex_88.hex_b6.Def_NCTBatch088
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_37.hex_6d.Def_NCTBatch090
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_5d.hex_b1.Def_NCTBatch104
import Definitions.hex_60.hex_50.Def_NCTBatch067

/- MIPRE.Foundations.SAT.AnswerVec -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The answer vector of a short answer determines it

`answerVec F m a` reads the tape holding `a` followed by blanks at the `2^m` positions the `m`-bit
strings number. When the tape's `a` fits in the first half of those positions, `2 |a| ≤ 2^m`, the
vector determines `a` (`answerVec_injective`): each cell `c < 2^{m-1}` is read off its two
positions, and the cells beyond hold blanks for both strings. The soundness of answer reduction
decodes the answer polynomials of a PCP proof this way.
-/

namespace MIPRE.SAT

open Cost LowDegree

/-- **Every position is numbered by an `m`-bit string.** -/
theorem exists_bitsVal_ofFn (m p : ℕ) (hp : p < 2 ^ m) :
    ∃ w : Fin m → Bool, bitsVal (List.ofFn w) = p := by
  let f : (Fin m → Bool) → Fin (2 ^ m) := fun w => ⟨bitsVal (List.ofFn w), by
    have := bitsVal_lt (List.ofFn w)
    rwa [List.length_ofFn] at this⟩
  have hinj : Function.Injective f := by
    intro w w' h
    have h' : bitsVal (List.ofFn w) = bitsVal (List.ofFn w') := congrArg Fin.val h
    exact List.ofFn_injective (bitsVal_injective (by simp) h')
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩ |>.2
  obtain ⟨w, hw⟩ := hsurj ⟨p, hp⟩
  exact ⟨w, congrArg Fin.val hw⟩

theorem cellBits_injective : Function.Injective cellBits := by
  intro a b h
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> first | rfl | simp [cellBits] at h

/-- **The answer vector of a short answer determines it.** -/
theorem answerVec_injective {F : Type*} [CommRing F] [Nontrivial F] (m : ℕ) {a b : BitStr}
    (ha : 2 * a.length ≤ 2 ^ m) (hb : 2 * b.length ≤ 2 ^ m)
    (h : answerVec F m a = answerVec F m b) : a = b := by
  have hofBool : Function.Injective (ofBool : Bool → F) := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [ofBool]
  have htape : ∀ p < 2 ^ m, tapeBits a p = tapeBits b p := by
    intro p hp
    obtain ⟨w, hw⟩ := exists_bitsVal_ofFn m p hp
    have := congrFun h w
    simp only [answerVec, hw] at this
    exact hofBool this
  refine List.ext_getElem? fun c => ?_
  by_cases hc : 2 * c + 1 < 2 ^ m
  · have h0 := htape (2 * c) (by omega)
    have h1 := htape (2 * c + 1) hc
    simp only [tapeBits, Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ two_pos] at h0
    have hodd : (2 * c + 1) % 2 = 1 := by omega
    have hdiv : (2 * c + 1) / 2 = c := by omega
    simp only [tapeBits, hodd, hdiv] at h1
    simp only [one_ne_zero, if_false] at h1
    exact cellBits_injective (Prod.ext h0 h1)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end MIPRE.SAT

end

/- MIPRE.Foundations.StrategyDilation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Dilating a POVM strategy to a projective one

A strategy built by a rigidity argument arrives as a family of POVMs on each party's register ---
averages of sandwiches, coarse-grainings, mixtures --- while the soundness theorems take
`TensorProductStrategy`, whose measurements are projective. Naimark's theorem closes the gap: each
family of POVMs is the compression, by one question-independent isometry `ancillaEmbed d a₀`, of a
projective family on `d × A` (`exists_projective_dilation`). This file packages that for a whole
two-party strategy and records the two facts a consumer needs:

* `povmValue_extVec2`: on the twice-extended state `extVec2 ψ a₀ b₀` a strategy has the value
  of its compression on `ψ`, so the dilated projective strategy has the value of the POVM strategy
  it came from;
* `inconsistency_extVec2`: likewise for the inconsistency of two measurement families, so a
  conclusion about the dilated strategy on the extended state reads back, through
  `POVM.compress`, as a conclusion about compressions on the original state.

`ancCompress a₀` is the compression of a single matrix and `POVM.compress a₀` of a POVM; the
latter is a POVM because the isometry preserves positivity and sends the identity to the identity.
`exists_projective_dilation_povm` is Naimark for a question-indexed family of bundled POVMs.
`MIPRE.Background.LIDT.Adapter.Registers` combines these with the reindexing of that file to state
the seeded low individual degree test's soundness for a POVM strategy.
-/

namespace MIPRE

open Matrix Kronecker
open scoped ComplexOrder MatrixOrder

/-! ## Compression by an inert ancilla -/

section Compress

variable {d Anc : Type*} [Fintype d] [DecidableEq d] [Fintype Anc] [DecidableEq Anc]

/-- The compression of an operator on `d × Anc` by the ancilla state `|a₀⟩`. -/
def ancCompress (a₀ : Anc) (X : Matrix (d × Anc) (d × Anc) ℂ) : Matrix d d ℂ :=
  (ancillaEmbed d a₀)ᴴ * (X * ancillaEmbed d a₀)

theorem ancCompress_posSemidef (a₀ : Anc) {X : Matrix (d × Anc) (d × Anc) ℂ}
    (hX : X.PosSemidef) : (ancCompress a₀ X).PosSemidef := by
  rw [ancCompress, ← Matrix.mul_assoc]
  exact hX.conjTranspose_mul_mul_same _

theorem ancCompress_one (a₀ : Anc) :
    ancCompress a₀ (1 : Matrix (d × Anc) (d × Anc) ℂ) = 1 := by
  rw [ancCompress, Matrix.one_mul, ancillaEmbed_isometry]

theorem ancCompress_sum {ι : Type*} (a₀ : Anc) (s : Finset ι)
    (X : ι → Matrix (d × Anc) (d × Anc) ℂ) :
    ancCompress a₀ (∑ i ∈ s, X i) = ∑ i ∈ s, ancCompress a₀ (X i) := by
  simp only [ancCompress, Matrix.sum_mul, Matrix.mul_sum]

theorem ancCompress_conjTranspose (a₀ : Anc) (X : Matrix (d × Anc) (d × Anc) ℂ) :
    (ancCompress a₀ X)ᴴ = ancCompress a₀ Xᴴ := by
  rw [ancCompress, ancCompress, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

variable {A : Type*} [Fintype A]

/-- **The compression of a POVM is a POVM.** -/
def POVM.compress (a₀ : Anc) (M : POVM A (d × Anc)) : POVM A d where
  mats a := ⟨ancCompress a₀ (M.mats a).val, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, ancCompress_conjTranspose,
      ← Matrix.star_eq_conjTranspose, selfAdjoint.mem_iff.mp (M.mats a).prop]⟩
  nonneg a :=
    Subtype.coe_le_coe.mp (Matrix.nonneg_iff_posSemidef.mpr
      (ancCompress_posSemidef a₀ (M.posSemidef a)))
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    show ∑ a, ancCompress a₀ (M.mats a).val = 1
    rw [← ancCompress_sum, POVM.sum_val, ancCompress_one]

@[simp] theorem POVM.compress_mats (a₀ : Anc) (M : POVM A (d × Anc)) (a : A) :
    ((M.compress a₀).mats a).val = ancCompress a₀ (M.mats a).val := rfl

end Compress

/-! ## The Born rule on the twice-extended state -/

section Ext

variable {dA dB Anc Bnc : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype Anc] [DecidableEq Anc] [Fintype Bnc] [DecidableEq Bnc]

omit [DecidableEq dA] [DecidableEq dB] in
/-- The Born probability, in the form the definitions of the value and the inconsistency use. -/
theorem bornProb_def (ψ : dA × dB → ℂ) (EA : Matrix dA dA ℂ) (EB : Matrix dB dB ℂ) :
    (star ψ ⬝ᵥ ((EA ⊗ₖ EB) *ᵥ ψ)).re = bornProb ψ EA EB := rfl

/-- `bornProb_extVec2`, with the compressions named. -/
theorem bornProb_extVec2_ancCompress (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (EA : Matrix (dA × Anc) (dA × Anc) ℂ) (EB : Matrix (dB × Bnc) (dB × Bnc) ℂ) :
    bornProb (extVec2 ψ a₀ b₀) EA EB
      = bornProb ψ (ancCompress a₀ EA) (ancCompress b₀ EB) :=
  bornProb_extVec2 ψ a₀ b₀ EA EB

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **A strategy on the twice-extended state has the value of its compression.** -/
theorem povmValue_extVec2 (G : Game X Y A B) (ψ : dA × dB → ℂ) (a₀ : Anc) (b₀ : Bnc)
    (MA : X → POVM A (dA × Anc)) (MB : Y → POVM B (dB × Bnc)) :
    povmValue G (extVec2 ψ a₀ b₀) MA MB
      = povmValue G ψ (fun x => (MA x).compress a₀) (fun y => (MB y).compress b₀) := by
  unfold povmValue condWin
  simp only [POVM.compress_mats, bornProb_extVec2_ancCompress]

/-- **Inconsistency on the twice-extended state is inconsistency of the compressions.** -/
theorem inconsistency_extVec2 [DecidableEq A] (μ : X → ℝ) (ψ : dA × dB → ℂ) (a₀ : Anc)
    (b₀ : Bnc) (M : X → POVM A (dA × Anc)) (N : X → POVM A (dB × Bnc)) :
    inconsistency μ (extVec2 ψ a₀ b₀) M N
      = inconsistency μ ψ (fun x => (M x).compress a₀) (fun x => (N x).compress b₀) := by
  unfold inconsistency
  simp only [bornProb_def, POVM.compress_mats, bornProb_extVec2_ancCompress]

end Ext

/-! ## Naimark dilation of a POVM strategy -/

section Dilate

variable {X A d : Type*} [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]

/-- **Naimark dilation of a question-indexed family of POVMs**: a projective family on `d × A`
whose compression by `|a₀⟩` is the given family, question by question. -/
theorem exists_projective_dilation_povm (M : X → POVM A d) (a₀ : A) :
    ∃ P : ProjectiveMeasurement X A (Matrix (d × A) (d × A) ℂ),
      ∀ x, (P.toPOVM x).compress a₀ = M x := by
  obtain ⟨P, hsa, hidem, hsum, hcomp⟩ := exists_projective_dilation a₀
    (E := fun x a => ((M x).mats a).val) (fun x a => (M x).posSemidef a)
    (fun x => POVM.sum_val (M x))
  exact ⟨⟨P, hsa, hidem, hsum⟩, fun x => POVM.ext' fun a => hcomp x a⟩

end Dilate

end MIPRE

end

/- MIPRE.Foundations.SAT.PcpFormat -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Executable specification and view checks for the classical PCP -/

namespace MIPRE.SAT

open Cost Cost.PolyTimeFun Polynomial

noncomputable def andProg : PolyTimeFun (Bool × Bool) Bool :=
  congr (ite fst snd (const false)) (fun p => p.1 && p.2)
    (by rintro ⟨a, b⟩; cases a <;> rfl)

theorem fold_and (l : List Bool) (a : Bool) :
    l.foldl (fun b c => b && c) a = (a && l.all id) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp only [List.foldl_cons, ih, List.all_cons, id_eq, Bool.and_assoc]

theorem esize_bool_le (b : Bool) : esize b ≤ 3 := by cases b <;> decide

/-- Test all supplied bits without interpreting their number as a binary magnitude. -/
noncomputable def allBoolProg : PolyTimeFun (List Bool) Bool :=
  let scan := foldlAdd andProg 3 (by
    intro s a
    have hb := esize_bool_le (andProg (s, a))
    simp only [Polynomial.eval_ofNat]
    omega)
  congr (scan.comp ((PolyTimeFun.id _).pair (const true))) (fun l => l.all id) (by
    intro l
    change l.foldl (fun a b => a && b) true = _
    rw [fold_and]
    rfl)

@[simp] theorem allBoolProg_apply (l : List Bool) : allBoolProg l = l.all id := rfl

/-- Check a list of coefficient widths against a binary-specified field degree. -/
noncomputable def widthsProg : PolyTimeFun (ℕ × List BitStr) Bool :=
  let item : PolyTimeFun (BitStr × ℕ) Bool :=
    ArrayProg.eqNat.comp ((unaryToBin.comp (length.comp fst)).pair snd)
  congr (allBoolProg.comp ((mapWith item).comp (snd.pair fst)))
    (fun p => p.2.all (fun b => decide (b.length = p.1))) (by intro p; simp [item])

@[simp] theorem widthsProg_apply (p : ℕ × List BitStr) :
    widthsProg p = p.2.all (fun b => decide (b.length = p.1)) := rfl

theorem widthsProg_true_iff (p : ℕ × List BitStr) :
    widthsProg p = true ↔ ∀ b ∈ p.2, b.length = p.1 := by simp

/-- The five finite conditions making a decider specification valid. -/
def validBool (p : DescInput) : Bool :=
  decide (p.1.2.2.2.1 ≤ p.1.2.2.1) &&
  decide (2 * Nat.size p.1.2.1 ≤ p.1.2.2.1) &&
  decide (esize p.1.1 ≤ p.1.2.2.2.2) &&
  decide (p.2.1.length ≤ p.1.2.2.2.1) && decide (p.2.2.length ≤ p.1.2.2.2.1)

/-- Uniform specification checking, including the actual encoded program size. -/
noncomputable def validProg : PolyTimeFun DescInput Bool :=
  let pars : PolyTimeFun DescInput (ℕ × ℕ × ℕ × ℕ) := snd.comp fst
  let n := fst.comp pars
  let T := fst.comp (snd.comp pars)
  let Q := fst.comp (snd.comp (snd.comp pars))
  let σ := snd.comp (snd.comp (snd.comp pars))
  let bits : PolyTimeFun ℕ BitStr := ofEncodeEq Nat.bits (fun _ => rfl)
  let logBits := length.comp (bits.comp n)
  let logn := unaryToBin.comp (append.comp (logBits.pair logBits))
  let progSize := unaryToBin.comp ((encodedSizeU Prog).comp (fst.comp fst))
  let lx := unaryToBin.comp (length.comp (fst.comp snd))
  let ly := unaryToBin.comp (length.comp (snd.comp snd))
  let c₁ := leNat.comp (Q.pair T)
  let c₂ := leNat.comp (logn.pair T)
  let c₃ := leNat.comp (progSize.pair σ)
  let c₄ := leNat.comp (lx.pair Q)
  let c₅ := leNat.comp (ly.pair Q)
  congr (ap₂ andProg (ap₂ andProg (ap₂ andProg (ap₂ andProg c₁ c₂) c₃) c₄) c₅)
    validBool (by intro p; simp [andProg, c₁, c₂, c₃, c₄, c₅, pars, n, T, Q, σ,
      logn, logBits, bits, progSize, lx, ly, validBool, two_mul, Nat.size_eq_bits_len])

@[simp] theorem validProg_apply (p : DescInput) : validProg p = validBool p := rfl

theorem validProg_true_iff (D : Prog) (n T Q σ : ℕ) (x y : BitStr) :
    validProg ((D, n, T, Q, σ), x, y) = true ↔ Valid D n T Q σ x y := by
  simp only [validProg_apply, validBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hQ, hn⟩, hσ⟩, hx⟩, hy⟩
    exact ⟨hQ, hn, hσ, hx, hy⟩
  · intro h
    exact ⟨⟨⟨⟨h.q_le, h.logn_le⟩, h.size_le⟩, h.x_le⟩, h.y_le⟩

/-- Check both coordinate-list lengths and every field coefficient width.
The first input pair supplies the binary degree and outer dimension. -/
noncomputable def viewFormatProg :
    PolyTimeFun ((ℕ × ℕ) × List BitStr × List BitStr) Bool :=
  let k : PolyTimeFun ((ℕ × ℕ) × List BitStr × List BitStr) ℕ := fst.comp fst
  let m := snd.comp fst
  let z := fst.comp snd
  let ev := snd.comp snd
  let lz := unaryToBin.comp (length.comp z)
  let lev := unaryToBin.comp (length.comp ev)
  let expect := addUnary.comp (m.pair (const (unary 6)))
  let lengths := ap₂ andProg (ArrayProg.eqNat.comp (lz.pair m))
    (ArrayProg.eqNat.comp (lev.pair expect))
  ap₂ andProg (ap₂ andProg lengths (widthsProg.comp (k.pair z))) (widthsProg.comp (k.pair ev))

theorem viewFormatProg_true_iff (P : PcpParams) (z ev : List BitStr) :
    viewFormatProg ((P.k, P.m'), z, ev) = true ↔ ViewFormat P z ev := by
  simp only [viewFormatProg, ap₂_apply, andProg, congr_apply, comp_apply, pair_apply,
    ArrayProg.eqNat_apply, unaryToBin_apply, length_apply, length_unary, fst_apply,
    snd_apply, addUnary_apply, const_apply, Bool.and_eq_true, decide_eq_true_eq,
    widthsProg_true_iff]
  constructor
  · rintro ⟨⟨⟨hz, he⟩, hwz⟩, hwe⟩
    exact ⟨hz, by omega, hwz, hwe⟩
  · intro h
    exact ⟨⟨⟨h.length_z, by rw [h.length_ev]; omega⟩, h.width_z⟩, h.width_ev⟩

end MIPRE.SAT

end

/- MIPRE.Foundations.CL.DetypingGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The finite typed and detyped games

This is the game at a fixed verifier index, before ambient-program compilation.
The detyped predicate accepts outside valid edge views. On valid views it calls
the original predicate. The answer alphabets here are unchanged; the separate
program-level cutoff and answer truncation obligations are not hidden here.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Finset Classical

theorem sampled_dist_cl {J : Type*} [Fintype J] [DecidableEq J]
    (L R : (J → ZMod 2) → (J → ZMod 2)) (x y : J → ZMod 2) :
    SampledGame.dist L R x y = clDist L R x y := by
  rw [SampledGame.dist_eq_card]
  unfold clDist
  congr 2
  apply congrArg Finset.card
  ext s
  simp

variable {T ι A B : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
  [Fintype A] [Fintype B]

set_option linter.unusedSectionVars false

/-- Typed questions carry a type and its sampled content. -/
abbrev Question (T ι : Type*) := T × (ι → ZMod 2)

/-- Embed a typed question using the type's fixed local graph view. -/
def question (E : T → T → Prop) [DecidableRel E] (w : Bool) (q : Question T ι) :
    Coord T ι → ZMod 2 := Sum.elim (view E w q.1) q.2

/-- A valid graph view decodes to its type. -/
theorem select_view (E : T → T → Prop) [DecidableRel E] (w : Bool) (u : T) :
    select E w (view E w u) = some u := by
  apply (select_eq_some_iff _ _ _ _).mpr
  constructor
  · funext p
    simp [view]
  · simp [view]

/-- The two players' families of valid graph views are disjoint. -/
theorem view_disjoint (E : T → T → Prop) [DecidableRel E] (u v : T) :
    view E false u ≠ view E true v := by
  intro h
  have hh := congrFun h (false, (false, u))
  simp [view, Graph.encode] at hh

/-- The detyped predicate: call the typed predicate on an edge view, otherwise accept. -/
def accepts (E : T → T → Prop) [DecidableRel E]
    (D : Question T ι → Question T ι → A → B → Bool)
    (x y : Coord T ι → ZMod 2) (a : A) (b : B) : Bool :=
  match select E false (pull .inl x), select E true (pull .inl y) with
  | some u, some v =>
    if E u v ∧ pull .inl x = view E false u ∧ pull .inl y = view E true v then
      D (u, pull .inr x) (v, pull .inr y) a b
    else true
  | _, _ => true

/-- On an edge, the fixed graph views make the detyped predicate exactly the typed one. -/
theorem accepts_question (E : T → T → Prop) [DecidableRel E]
    (D : Question T ι → Question T ι → A → B → Bool)
    (x y : Question T ι) (h : E x.1 y.1) (a : A) (b : B) :
    accepts E D (question E false x) (question E true y) a b = D x y a b := by
  unfold accepts question
  change (match select E false (view E false x.1), select E true (view E true y.1) with
    | some u, some v =>
      if E u v ∧ view E false x.1 = view E false u ∧ view E true y.1 = view E true v then
        D (u, x.2) (v, y.2) a b else true
    | _, _ => true) = _
  rw [select_view, select_view]
  simp [h]

/-- Ordered adjacent pairs, including loops. -/
abbrev Edge (E : T → T → Prop) [DecidableRel E] := ↥(Graph.edges E)

/-- The typed sample space is an ordered edge together with one common content seed. -/
abbrev TypedSeed (E : T → T → Prop) [DecidableRel E] (ι : Type*) := Edge E × (ι → ZMod 2)

/-- One player's typed question from an edge and common seed. -/
def typedQuestion {ℓ : ℕ} {E : T → T → Prop} [DecidableRel E]
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (w : Bool) (z : TypedSeed E ι) : Question T ι :=
  let u := if w then z.1.val.2 else z.1.val.1
  (u, (P w u).eval z.2)

/-- The actual finite typed game, sampling a uniform ordered edge and common seed. -/
def typedGame {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) : Game (Question T ι) (Question T ι) A B := by
  letI : Nonempty (Edge E) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  exact SampledGame.game (typedQuestion (E := E) P false) (typedQuestion P true) D

/-- The actual finite detyped game, using the constructed CL presentations. -/
def game {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) :
    Game (Coord T ι → ZMod 2) (Coord T ι → ZMod 2) A B :=
  SampledGame.game (presentation E false (P false)).eval
    (presentation E true (P true)).eval (accepts E D)

/-- The finite game's law is the library's CL distribution of the constructed presentations. -/
theorem game_mu_eq_clDist {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (x y : Coord T ι → ZMod 2) :
    (game E P D).μ x y = clDist (presentation E false (P false)).eval
      (presentation E true (P true)).eval x y := by
  change SampledGame.dist (presentation E false (P false)).eval
    (presentation E true (P true)).eval x y = _
  exact sampled_dist_cl _ _ _ _

/-- Restrict the strategy's measurements to fixed graph views; its state and dimensions persist. -/
def restrict {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (S : TensorProductStrategy (game E P D)) :
    TensorProductStrategy (typedGame E hne P D) :=
  S.relabel (typedGame E hne P D) (question E false) (question E true) (.refl A) (.refl B)

/-- Restriction literally preserves the shared state. -/
theorem restrict_state {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (S : TensorProductStrategy (game E P D)) :
    (restrict E hne P D S).ψ = S.ψ := rfl

/-- Conditional failure agrees on every edge, with no change of state. -/
theorem restrict_failAt {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (S : TensorProductStrategy (game E P D))
    (x y : Question T ι) (h : E x.1 y.1) :
    (restrict E hne P D S).failAt x y = S.failAt (question E false x) (question E true y) := by
  unfold TensorProductStrategy.failAt TensorProductStrategy.succAt
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (if D x y a b then (1 : ℝ) else 0) * _ =
    (if accepts E D (question E false x) (question E true y) a b then 1 else 0) * _
  rw [accepts_question E D x y h]
  rfl

/-- The typed failure is the uniform edge-and-content average of the restricted failures. -/
theorem typed_failure {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (S : TensorProductStrategy (typedGame E hne P D)) :
    1 - S.value =
      (∑ uv ∈ Graph.edges E, ∑ v : ι → ZMod 2,
        S.failAt (uv.1, (P false uv.1).eval v) (uv.2, (P true uv.2).eval v)) /
      ((Graph.edges E).card * Fintype.card (ι → ZMod 2)) := by
  let _ : Nonempty (Edge E) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine (SampledGame.one_sub_value (typedQuestion (E := E) P false) (typedQuestion P true) D S).trans ?_
  simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, Fintype.sum_prod_type,
    typedQuestion, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact Finset.sum_coe_sort (Graph.edges E) (fun uv => ∑ v : ι → ZMod 2,
    S.failAt (uv.1, (P false uv.1).eval v) (uv.2, (P true uv.2).eval v))

/-- The detyped failure is the uniform average over its independent graph and content seeds. -/
theorem failure {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (S : TensorProductStrategy (game E P D)) :
    1 - S.value =
      (∑ g : Graph.Coord T → ZMod 2, ∑ v : ι → ZMod 2,
        S.failAt ((presentation E false (P false)).eval (Sum.elim g v))
          ((presentation E true (P true)).eval (Sum.elim g v))) /
      ((16 : ℝ) ^ Fintype.card T * Fintype.card (ι → ZMod 2)) := by
  refine (SampledGame.one_sub_value _ _ _ S).trans ?_
  let e := Equiv.sumArrowEquivProdArrow (Graph.Coord T) ι (ZMod 2)
  have hc := Fintype.card_congr e
  rw [hc, Fintype.card_prod, Graph.card_seeds, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [← Fintype.sum_prod_type']
  exact (e.symm.sum_comp (fun z => S.failAt
    ((presentation E false (P false)).eval z) ((presentation E true (P true)).eval z))).symm

end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.CL.DetypingProgFinite -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Total finite query programs

A fixed finite data table is an actual closed ambient program, total on every
tree and polynomial in the size of that tree. The constants depend on the table;
this lemma makes no uniform polynomial claim about its construction.
-/

namespace MIPRE.Cost.PolyTimeFun

open Polynomial

theorem bits_prefix_unique (a b : Data) (xs ys : BitStr)
    (h : a.toBits ++ xs = b.toBits ++ ys) : a = b ∧ xs = ys := by
  induction a generalizing b xs ys with
  | nil =>
    cases b with
    | nil => simpa [Data.toBits] using h
    | cons b c => simp [Data.toBits] at h
  | cons a c iha ihc =>
    cases b with
    | nil => simp [Data.toBits] at h
    | cons b d =>
      have h' : a.toBits ++ (c.toBits ++ xs) = b.toBits ++ (d.toBits ++ ys) := by
        simpa [Data.toBits, List.append_assoc] using h
      obtain ⟨hab, hcd⟩ := iha b _ _ h'
      obtain ⟨hcd', hxy⟩ := ihc d xs ys hcd
      exact ⟨by rw [hab, hcd'], hxy⟩

/-- Equality of arbitrary trees, through their injective serialization. -/
noncomputable def treeEq : PolyTimeFun (Data × Data) Bool :=
  congr (ap₂ SAT.ArrayProg.eqBits (toBits.comp fst) (toBits.comp snd))
    (fun p => decide (p.1 = p.2)) (by
      intro p
      simp only [ap₂_apply, comp_apply, toBits_apply, fst_apply, snd_apply,
        SAT.ArrayProg.eqBits_apply]
      congr 1
      apply propext
      constructor
      · intro h
        exact (bits_prefix_unique p.1 p.2 [] [] (by simpa using h)).1
      · exact congrArg Data.toBits)

@[simp] theorem treeEq_apply (p : Data × Data) : treeEq p = decide (p.1 = p.2) := rfl

/-- A tree's right child, with a fixed default for a leaf. -/
noncomputable def treeTail : PolyTimeFun Data Data where
  toFun d := match d with | .nil => .nil | .cons _ b => b
  code := Prog.sndProg
  closed := Prog.sndProg_wellScoped
  timeBound := X + C 2
  computes d := by
    cases d with
    | nil => exact ⟨2, by simp, Eval.elim_nil (by simp) (Eval.nil _)⟩
    | cons a b =>
      exact ⟨b.size + 2, by simp only [esize_data, Data.size_cons,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega,
        Prog.sndProg_runs a b⟩

@[simp] theorem treeTail_cons (a b : Data) : treeTail (.cons a b) = b := rfl

/-- A tree's left child, with a fixed default for a leaf. -/
noncomputable def treeHead : PolyTimeFun Data Data where
  toFun d := match d with | .nil => .nil | .cons a _ => a
  code := Prog.fstProg
  closed := Prog.fstProg_wellScoped
  timeBound := X + C 2
  computes d := by
    cases d with
    | nil => exact ⟨2, by simp, Eval.elim_nil (by simp) (Eval.nil _)⟩
    | cons a b =>
      exact ⟨a.size + 2, by simp only [esize_data, Data.size_cons,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega,
        Prog.fstProg_runs a b⟩

@[simp] theorem treeHead_cons (a b : Data) : treeHead (.cons a b) = a := rfl

/-- Pair two raw trees. -/
noncomputable def treePair : PolyTimeFun (Data × Data) Data :=
  ofEncodeEq (fun p => Data.cons p.1 p.2) (fun _ => rfl)

@[simp] theorem treePair_apply (p : Data × Data) : treePair p = .cons p.1 p.2 := rfl

/-- First matching key, or `nil`. The function assigned to keys need not itself
be computable: only its finitely many values become constants in the program. -/
noncomputable def finiteTable (f : Data → Data) : List Data → PolyTimeFun Data Data
  | [] => const .nil
  | a :: as => ite (ap₂ treeEq (id Data) (const a)) (const (f a)) (finiteTable f as)

theorem finiteTable_apply_of_mem (f : Data → Data) (xs : List Data) (d : Data)
    (hd : d ∈ xs) : finiteTable f xs d = f d := by
  induction xs with
  | nil => simp at hd
  | cons a as ih =>
    simp only [finiteTable, ite_apply, ap₂_apply, treeEq_apply, id_apply, const_apply]
    by_cases h : d = a
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (List.mem_cons.mp hd |>.resolve_left h)

/-- Every fixed function on a finite, faithfully encoded domain has a concrete
polynomial-time table program. No uniform bound in the domain's cardinality is asserted. -/
noncomputable def finiteFunction {α β : Type*} [Fintype α]
    [SizedEncoding α] [SizedEncoding β] (f : α → β) : PolyTimeFun α β := by
  classical
  let xs := (Finset.univ.image (encode : α → Data)).toList
  let answer := fun d => ((decode d : Option α).map (fun a => encode (f a))).getD .nil
  let table := finiteTable answer xs
  exact {
    toFun := f
    code := table.code
    closed := table.closed
    timeBound := table.timeBound
    computes := fun a => by
      obtain ⟨t, ht, hr⟩ := table.computes (encode a)
      have ha : encode a ∈ xs := by simp [xs]
      have he : table (encode a) = encode (f a) := by
        rw [finiteTable_apply_of_mem answer xs _ ha]
        simp [answer, SizedEncoding.decode_encode]
      rw [he] at hr
      exact ⟨t, ht, hr⟩ }

@[simp] theorem finiteFunction_apply {α β : Type*} [Fintype α]
    [SizedEncoding α] [SizedEncoding β] (f : α → β) (a : α) : finiteFunction f a = f a := rfl

end MIPRE.Cost.PolyTimeFun

end

/- MIPRE.Foundations.SAT.GatePadding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Exact gate-count padding

Our circuit representation designates its last gate as the output. To add any
number of gates while retaining that convention, append copying OR gates, each
reading the previous output twice. Every former output has fan-out two; the new
output is terminal. This realizes the exact-size padding required by
`prop:explicit-padded-succinct-deciders`, without a separate output-wire index.
-/

namespace MIPRE.SAT.Circuit

open Cost Cost.PolyTimeFun

/-- Append one gate copying the previous output. -/
def copyOutput (C : Circuit) : Circuit :=
  ⟨C.inputs, C.gates ++ [Gate.or (C.gates.length - 1) (C.gates.length - 1)]⟩

theorem terminal_of_refsLt (C : Circuit) (h : C.RefsLt) :
    C.fanout (C.gates.length - 1) = 0 := by
  have hz : ∀ g ∈ C.gates, g.refs.count (C.gates.length - 1) = 0 := by
    intro g hg
    apply List.count_eq_zero.mpr
    intro hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have := h i hi _ hmem
    omega
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
  exact hz g hg

/-- A copying gate preserves the circuit's value. -/
theorem eval_copyOutput (C : Circuit) (hne : C.gates ≠ []) (x : ℕ → Bool) :
    (copyOutput C).eval x = C.eval x := by
  have hlen : 0 < C.gates.length := List.length_pos_iff.mpr hne
  have hne' : (copyOutput C).gates ≠ [] := by simp [copyOutput]
  rw [Circuit.eval, if_neg hne', Circuit.eval, if_neg hne]
  change (copyOutput C).valueAt x ((C.gates ++ [_]).length - 1) = _
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [Circuit.valueAt_eq]
  change ((C.gates ++ [_]).getD C.gates.length (.const false)).eval x _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some, Gate.eval]
  rw [Fml.Circuit.getD_ofFn_valueAt _ _ _ _ (by omega), Bool.or_self]
  exact Fml.Circuit.valueAt_append _ _ _ _ _ (by omega)

/-- A copying gate preserves topological order, fan-out two, and a terminal output. -/
theorem wellFormed_copyOutput {C : Circuit} (hC : C.WellFormed) : (copyOutput C).WellFormed := by
  have hlen : 0 < C.gates.length := List.length_pos_iff.mpr hC.nonempty
  have href : (copyOutput C).RefsLt := by
    intro k hk u hu
    change k < (C.gates ++ [Gate.or (C.gates.length - 1) (C.gates.length - 1)]).length at hk
    change u ∈ (C.gates ++ [_])[k].refs at hu
    by_cases hold : k < C.gates.length
    · rw [List.getElem_append_left hold] at hu
      exact hC.refs_lt k hold u hu
    · have he : k = C.gates.length := by
        simp only [List.length_append, List.length_singleton] at hk
        omega
      subst k
      rw [List.getElem_append_right (by omega)] at hu
      simp only [Nat.sub_self, List.getElem_cons_zero, Gate.refs, List.mem_cons,
        List.not_mem_nil, or_false, or_self] at hu
      omega
  refine ⟨href, ?_, ?_, terminal_of_refsLt _ href, by simp [copyOutput]⟩
  · intro i hi
    have hi' : Gate.input i ∈ C.gates := by simpa [copyOutput] using hi
    exact hC.inputs_lt i hi'
  · intro u
    have hbase := hC.fanout_le u
    change (C.gates.map (fun g => g.refs.count u)).sum ≤ 2 at hbase
    by_cases hu : u = C.gates.length - 1
    · subst u
      have ht := hC.output_terminal
      change (C.gates.map (fun g => g.refs.count (C.gates.length - 1))).sum = 0 at ht
      simp only [copyOutput, fanout, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      rw [ht]
      simp [Gate.refs]
    · simpa [copyOutput, fanout, Gate.refs, hu, Ne.symm hu] using hbase

/-- Append exactly `k` copying gates. -/
def padGates (C : Circuit) (k : ℕ) : Circuit :=
  ⟨C.inputs, C.gates ++ (List.range' (C.gates.length - 1) k).map (fun i => Gate.or i i)⟩

@[simp] theorem padGates_inputs (C : Circuit) (k : ℕ) : (padGates C k).inputs = C.inputs := rfl

@[simp] theorem padGates_size (C : Circuit) (k : ℕ) : (padGates C k).size = C.size + k := by
  simp [padGates, size]

@[simp] theorem padGates_zero (C : Circuit) : padGates C 0 = C := by cases C; simp [padGates]

theorem padGates_succ (C : Circuit) (hne : C.gates ≠ []) (k : ℕ) :
    padGates C (k + 1) = copyOutput (padGates C k) := by
  have hlen : 0 < C.gates.length := List.length_pos_iff.mpr hne
  have he : C.gates.length - 1 + k = C.gates.length + k - 1 := by omega
  simp [padGates, copyOutput, List.range'_concat, he, List.append_assoc]

/-- Exact gate padding preserves well-formedness. -/
theorem wellFormed_padGates {C : Circuit} (hC : C.WellFormed) (k : ℕ) :
    (padGates C k).WellFormed := by
  induction k with
  | zero => simpa using hC
  | succ k ih => rw [padGates_succ C hC.nonempty]; exact wellFormed_copyOutput ih

/-- Exact gate padding preserves the function on every input. -/
theorem eval_padGates {C : Circuit} (hC : C.WellFormed) (k : ℕ) (x : ℕ → Bool) :
    (padGates C k).eval x = C.eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [padGates_succ C hC.nonempty, eval_copyOutput _ (wellFormed_padGates hC k).nonempty, ih]

/-- The pair representation of a circuit has the same encoding. -/
noncomputable def partsProg : PolyTimeFun Circuit (ℕ × List Gate) :=
  ofEncodeEq (fun C => (C.inputs, C.gates)) (fun _ => rfl)

/-- Construct exact gate padding in polynomial time in the original circuit and
the number of padding gates, supplied in unary. -/
noncomputable def padGatesProg : PolyTimeFun (Circuit × Unary) Circuit :=
  let parts := partsProg.comp fst
  let gs := snd.comp parts
  let start := unaryToBin.comp (tail.comp (length.comp gs))
  let extra := (map (Gate.orF.comp ((PolyTimeFun.id _).pair (PolyTimeFun.id _)))).comp
    (ap₂ range'P start snd)
  PolyTimeFun.cast ((fst.comp parts).pair (ap₂ append gs extra))
    (fun p => padGates p.1 p.2.length) (by
      intro p
      simp only [parts, gs, extra, start, partsProg, pair_apply, comp_apply, fst_apply,
        ap₂_apply, append_apply, snd_apply,
        map_apply, range'P_apply, unaryToBin_apply, tail_apply, length_apply,
        List.length_tail, length_unary, Gate.orF]
      rfl)

@[simp] theorem padGatesProg_apply (p : Circuit × Unary) :
    padGatesProg p = padGates p.1 p.2.length := rfl

end MIPRE.SAT.Circuit

end

/- MIPRE.Foundations.SAT.InputRoutingProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-!
# Effective lookup of the preceding input copy

The field evaluator scans the already supplied gate/value pairs. A read of
input `i` uses the last value attached to an earlier input gate for `i`, or
the external input value if there is no such gate. Binary indices are compared
directly; malformed large indices never cause unary expansion.
-/

namespace MIPRE.SAT.Circuit

open Cost Cost.PolyTimeFun Polynomial

/-- Test whether a gate reads the specified external input. -/
noncomputable def matchesInputProg : PolyTimeFun (ℕ × Gate) Bool :=
  congr (MIPRE.SAT.PolyTimeFun.casesGate ArrayProg.eqNat
    (const false) (const false) (const false) (const false))
    (fun p => decide (p.2 = .input p.1)) (by
      rintro ⟨i, g⟩
      cases g with
      | input j => change decide (i = j) = decide (Gate.input j = Gate.input i); simp [eq_comm]
      | const b => rfl
      | and u v => rfl
      | or u v => rfl
      | not u => rfl)

@[simp] theorem matchesInputProg_apply (p : ℕ × Gate) :
    matchesInputProg p = decide (p.2 = .input p.1) := rfl

variable {α : Type*} [SizedEncoding α]

/-- Last supplied value of an input gate for `i`, with a supplied initial value. -/
def lastInputValue (l : List (Gate × α)) (i : ℕ) (initial : α) : α :=
  l.foldl (fun acc p => if p.1 = .input i then p.2 else acc) initial

@[simp] theorem lastInputValue_append (l r : List (Gate × α)) (i : ℕ) (a : α) :
    lastInputValue (l ++ r) i a = lastInputValue r i (lastInputValue l i a) := by
  exact List.foldl_append

/-- The executable scan reads exactly the variable selected by input-copy routing. -/
theorem lastInputValue_range (C : Circuit) (k i : ℕ) (x w : ℕ → α) :
    lastInputValue ((List.range k).map (fun j => (C.gates.getD j (.const false), w j)))
      i (x i) = Sum.elim x w (C.inputRef k i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, lastInputValue_append]
    change (if C.gates.getD k (.const false) = .input i then w k else
      lastInputValue ((List.range k).map (fun j => (C.gates.getD j (.const false), w j)))
        i (x i)) = _
    rw [ih]
    by_cases h : C.gates.getD k (.const false) = .input i
    · simp only [inputRef, inputOwner]; simp only [h, if_true]; simp
    · simp only [inputRef, inputOwner]; simp only [h, if_false]

def inputStep (s : ℕ × α) (p : Gate × α) : ℕ × α :=
  (s.1, if p.1 = .input s.1 then p.2 else s.2)

noncomputable def inputStepProg : PolyTimeFun ((ℕ × α) × (Gate × α)) (ℕ × α) :=
  congr ((fst.comp fst).pair
    (ite (ap₂ matchesInputProg (fst.comp fst) (fst.comp snd)) (snd.comp snd) (snd.comp fst)))
    (fun p => inputStep p.1 p.2) (by intro p; simp [inputStep])

theorem fold_inputStep (l : List (Gate × α)) (i : ℕ) (initial : α) :
    l.foldl inputStep (i, initial) = (i, lastInputValue l i initial) := by
  induction l generalizing initial with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons, inputStep, ih, lastInputValue]

/-- The last-input-value scan, with an ambient polynomial running-time proof. -/
noncomputable def lastInputValueProg : PolyTimeFun ((ℕ × α) × List (Gate × α)) α :=
  let scan := foldlAdd inputStepProg X (by
    rintro ⟨i, a⟩ ⟨g, b⟩
    change esize (inputStep (i, a) (g, b)) ≤ _
    simp only [inputStep, esize_prod, Polynomial.eval_X]
    split_ifs <;> omega)
  congr (snd.comp (scan.comp (snd.pair fst)))
    (fun p => lastInputValue p.2 p.1.1 p.1.2) (by
      rintro ⟨⟨i, a⟩, l⟩
      change (l.foldl inputStep (i, a)).2 = _
      rw [fold_inputStep])

@[simp] theorem lastInputValueProg_apply (p : (ℕ × α) × List (Gate × α)) :
    lastInputValueProg p = lastInputValue p.2 p.1.1 p.1.2 := rfl

end MIPRE.SAT.Circuit

end

/- MIPRE.Foundations.CL.DetypingSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Same-state soundness of finite-game detyping

Restricting to the fixed graph views gives a strategy for the typed game on
literally the same state. The only loss is conditioning on the valid graph
event. This proves the finite-game core of `types.tex`, `lem:detyping-verifiers`;
the program's answer cutoff and runtime remain separate obligations.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Finset Classical

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

/-- Conditioning a nonnegative quantity on valid graph seeds costs at most `16 ^ |T|`. -/
theorem valid_average_le (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (f : (Graph.Coord T → ZMod 2) → (ι → ZMod 2) → ℝ) (hf : ∀ g v, 0 ≤ f g v) :
    (∑ g ∈ Graph.validSeeds E, ∑ v, f g v) /
        ((Graph.validSeeds E).card * Fintype.card (ι → ZMod 2)) ≤
      (16 : ℝ) ^ Fintype.card T *
        ((∑ g, ∑ v, f g v) / ((16 : ℝ) ^ Fintype.card T * Fintype.card (ι → ZMod 2))) := by
  have hv : (0 : ℝ) < Fintype.card (ι → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have he : (1 : ℝ) ≤ (Graph.edges E).card := by exact_mod_cast hne.card_pos
  have hp : (16 : ℝ) ^ Fintype.card T ≠ 0 := pow_ne_zero _ (by norm_num)
  have hnonneg : 0 ≤ ∑ g ∈ Graph.validSeeds E, ∑ v, f g v :=
    Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun v _ => hf g v
  have hsub : (∑ g ∈ Graph.validSeeds E, ∑ v, f g v) ≤ ∑ g, ∑ v, f g v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun g _ _ => Finset.sum_nonneg fun v _ => hf g v)
  rw [Graph.card_validSeeds]
  calc
    _ ≤ (∑ g ∈ Graph.validSeeds E, ∑ v, f g v) / Fintype.card (ι → ZMod 2) := by
      apply div_le_div_of_nonneg_left hnonneg hv
      nlinarith
    _ ≤ (∑ g, ∑ v, f g v) / Fintype.card (ι → ZMod 2) :=
      div_le_div_of_nonneg_right hsub hv.le
    _ = _ := by field_simp

/-- Exact identification of the restricted strategy's failure with conditional detyped failure. -/
theorem restrict_failure_eq {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (S : TensorProductStrategy (game E P D)) :
    1 - (restrict E hne P D S).value =
      (∑ g ∈ Graph.validSeeds E, ∑ v : ι → ZMod 2,
        S.failAt ((presentation E false (P false)).eval (Sum.elim g v))
          ((presentation E true (P true)).eval (Sum.elim g v))) /
        ((Graph.validSeeds E).card * Fintype.card (ι → ZMod 2)) := by
  rw [typed_failure, conditional_average E hE P hP hℓ]
  congr 1
  apply Finset.sum_congr rfl
  intro uv huv
  apply Finset.sum_congr rfl
  intro v _
  exact restrict_failAt E hne P D S _ _ (Finset.mem_filter.mp huv).2

/-- The finite-game detyping reduction, with the source's explicit soundness factor. -/
theorem restrict_failure_le {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (S : TensorProductStrategy (game E P D)) :
    1 - (restrict E hne P D S).value ≤ (16 : ℝ) ^ Fintype.card T * (1 - S.value) := by
  rw [restrict_failure_eq E hE hne P hP hℓ D S, failure E P D S]
  exact valid_average_le E hne _ (fun _ _ => S.failAt_nonneg _ _)

/-- A near-perfect detyped strategy yields the claimed same-state typed strategy. -/
theorem restrict_value_ge {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) (S : TensorProductStrategy (game E P D))
    {ε : ℝ} (hS : 1 - ε ≤ S.value) :
    1 - (16 : ℝ) ^ Fintype.card T * ε ≤ (restrict E hne P D S).value := by
  have h := restrict_failure_le E hE hne P hP hℓ D S
  have hp : 0 ≤ (16 : ℝ) ^ Fintype.card T := pow_nonneg (by norm_num) _
  nlinarith

end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.CL.DetypingModel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-! # Same-state soundness of finite-game detyping, in a bipartite model

The detyping restriction of `MIPRE/Foundations/CL/DetypingSoundness.lean` (the finite-game core
of `lem:detyping-verifiers`) uses nothing of a tensor-product strategy but its conditional
failures, their nonnegativity and the averaging identity of a sampled game. It is restated here
for POVM families in a bipartite model (Phase 2 of `planning/mipco-track.md`): the families of a
strategy for the detyped game, read at the fixed graph views, are a strategy for the typed game in
the same model, and it fails at most `16^{|T|}` times as often
(`CL.Detyping.restrict_povmValue_ge`). Its readings in the two values —
`CL.Detyping.quantumValue_typedGame_ge` and `CL.Detyping.commutingOperatorValue_typedGame_ge` —
bound the typed game's value below by the detyped game's, through a supremum
(`one_sub_mul_one_sub_iSup_le`).
-/

noncomputable section

namespace MIPRE

open Finset Classical

/-- **An affine transfer of values survives the supremum.** If every value `v i` gives
`1 - c (1 - v i) ≤ Q`, with `c ≥ 1` and `Q ≥ 0`, then so does their supremum. -/
theorem one_sub_mul_one_sub_iSup_le {ι : Sort*} (v : ι → ℝ) {c Q : ℝ} (hc : 1 ≤ c) (hQ : 0 ≤ Q)
    (h : ∀ i, 1 - c * (1 - v i) ≤ Q) :
    1 - c * (1 - ⨆ i, v i) ≤ Q := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty]
    nlinarith
  · by_contra hcon
    rw [not_le] at hcon
    have hc0 : 0 < c := by linarith
    have hlt : 1 - (1 - Q) / c < ⨆ i, v i := by
      have h1 : (1 - ⨆ i, v i) < (1 - Q) / c := by
        rw [lt_div_iff₀ hc0]
        linarith
      linarith
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hlt
    have h2 : c * (1 - v i) < 1 - Q := by
      have h3 : 1 - v i < (1 - Q) / c := by linarith
      calc c * (1 - v i) < c * ((1 - Q) / c) := mul_lt_mul_of_pos_left h3 hc0
        _ = 1 - Q := by field_simp
    linarith [h i]

namespace SampledGame

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

/-- **The failure probability of a strategy in a model is the uniform average of its conditional
failures** — `one_sub_value` for POVM families in a bipartite model. -/
theorem one_sub_povmValue [Nonempty S] {A B : Type*} [Fintype A] [Fintype B]
    (qA : S → X) (qB : S → Y) (D : X → Y → A → B → Bool) {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞]
    [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
    [PartialOrder 𝒜] [PartialOrder ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ) (MA : X → POVMIn A 𝒜)
    (MB : Y → POVMIn B ℬ) :
    1 - M.povmValue (game qA qB D) MA MB
      = (∑ s, M.condFail (game qA qB D) MA MB (qA s) (qB s)) / Fintype.card S := by
  rw [M.one_sub_povmValue_eq]
  exact sum_dist_mul qA qB (M.condFail (game qA qB D) MA MB)

end SampledGame

namespace CL.Detyping

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [PartialOrder ℬ]
  (M : BipartiteModel 𝒞 𝒜 ℬ)

set_option linter.unusedSectionVars false

/-- Conditional failure agrees on every edge: the restricted families, at a typed question pair
on an edge, fail exactly as the original ones at the embedded questions. -/
theorem restrict_condFail_eq {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (D : Question T ι → Question T ι → A → B → Bool)
    (MA : (Coord T ι → ZMod 2) → POVMIn A 𝒜) (MB : (Coord T ι → ZMod 2) → POVMIn B ℬ)
    (x y : Question T ι) (h : E x.1 y.1) :
    M.condFail (typedGame E hne P D) (fun x => MA (question E false x))
        (fun y => MB (question E true y)) x y
      = M.condFail (game E P D) MA MB (question E false x) (question E true y) := by
  unfold BipartiteModel.condFail BipartiteModel.condWin
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (if D x y a b then (1 : ℝ) else 0) * _ =
    (if accepts E D (question E false x) (question E true y) a b then 1 else 0) * _
  rw [accepts_question E D x y h]

/-- The typed failure is the uniform edge-and-content average of the conditional failures. -/
theorem typed_failure_povm {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (D : Question T ι → Question T ι → A → B → Bool)
    (MA : Question T ι → POVMIn A 𝒜) (MB : Question T ι → POVMIn B ℬ) :
    1 - M.povmValue (typedGame E hne P D) MA MB =
      (∑ uv ∈ Graph.edges E, ∑ v : ι → ZMod 2,
        M.condFail (typedGame E hne P D) MA MB (uv.1, (P false uv.1).eval v)
          (uv.2, (P true uv.2).eval v)) /
      ((Graph.edges E).card * Fintype.card (ι → ZMod 2)) := by
  let _ : Nonempty (Edge E) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine (SampledGame.one_sub_povmValue (typedQuestion (E := E) P false) (typedQuestion P true) D
    M MA MB).trans ?_
  simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, Fintype.sum_prod_type,
    typedQuestion, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact Finset.sum_coe_sort (Graph.edges E) (fun uv => ∑ v : ι → ZMod 2,
    M.condFail (typedGame E hne P D) MA MB (uv.1, (P false uv.1).eval v)
      (uv.2, (P true uv.2).eval v))

/-- The detyped failure is the uniform average over its independent graph and content seeds. -/
theorem failure_povm {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → B → Bool)
    (MA : (Coord T ι → ZMod 2) → POVMIn A 𝒜) (MB : (Coord T ι → ZMod 2) → POVMIn B ℬ) :
    1 - M.povmValue (game E P D) MA MB =
      (∑ g : Graph.Coord T → ZMod 2, ∑ v : ι → ZMod 2,
        M.condFail (game E P D) MA MB ((presentation E false (P false)).eval (Sum.elim g v))
          ((presentation E true (P true)).eval (Sum.elim g v))) /
      ((16 : ℝ) ^ Fintype.card T * Fintype.card (ι → ZMod 2)) := by
  refine (SampledGame.one_sub_povmValue _ _ _ M MA MB).trans ?_
  let e := Equiv.sumArrowEquivProdArrow (Graph.Coord T) ι (ZMod 2)
  have hc := Fintype.card_congr e
  rw [hc, Fintype.card_prod, Graph.card_seeds, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [← Fintype.sum_prod_type']
  exact (e.symm.sum_comp (fun z => M.condFail (game E P D) MA MB
    ((presentation E false (P false)).eval z) ((presentation E true (P true)).eval z))).symm

/-- The restricted families' failure is the detyped failure conditioned on valid graph seeds. -/
theorem restrict_failure_eq_povm {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → B → Bool)
    (MA : (Coord T ι → ZMod 2) → POVMIn A 𝒜) (MB : (Coord T ι → ZMod 2) → POVMIn B ℬ) :
    1 - M.povmValue (typedGame E hne P D) (fun x => MA (question E false x))
        (fun y => MB (question E true y)) =
      (∑ g ∈ Graph.validSeeds E, ∑ v : ι → ZMod 2,
        M.condFail (game E P D) MA MB ((presentation E false (P false)).eval (Sum.elim g v))
          ((presentation E true (P true)).eval (Sum.elim g v))) /
        ((Graph.validSeeds E).card * Fintype.card (ι → ZMod 2)) := by
  rw [typed_failure_povm, conditional_average E hE P hP hℓ]
  congr 1
  apply Finset.sum_congr rfl
  intro uv huv
  apply Finset.sum_congr rfl
  intro v _
  exact restrict_condFail_eq M E hne P D MA MB _ _ (Finset.mem_filter.mp huv).2

variable [StarOrderedRing 𝒜] [StarOrderedRing ℬ]

/-- **The finite-game detyping reduction, in a bipartite model**, with the source's soundness
factor `16^{|T|}`. -/
theorem restrict_failure_le_povm {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (hψ : ‖M.ψ‖ = 1) (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → B → Bool)
    (MA : (Coord T ι → ZMod 2) → POVMIn A 𝒜) (MB : (Coord T ι → ZMod 2) → POVMIn B ℬ) :
    1 - M.povmValue (typedGame E hne P D) (fun x => MA (question E false x))
        (fun y => MB (question E true y))
      ≤ (16 : ℝ) ^ Fintype.card T * (1 - M.povmValue (game E P D) MA MB) := by
  rw [restrict_failure_eq_povm M E hE hne P hP hℓ D MA MB, failure_povm M E P D MA MB]
  exact valid_average_le E hne _ (fun _ _ => M.condFail_nonneg hψ _ _)

/-- **Same-state soundness of detyping, in a bipartite model** (`lem:transports-model`): families of
value at least `1 - ε` for the detyped game, read at the fixed graph views, have value at least
`1 - 16^{|T|} ε` for the typed game, in the same model. -/
theorem restrict_povmValue_ge {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (hψ : ‖M.ψ‖ = 1) (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → B → Bool)
    (MA : (Coord T ι → ZMod 2) → POVMIn A 𝒜) (MB : (Coord T ι → ZMod 2) → POVMIn B ℬ)
    {ε : ℝ} (hS : 1 - ε ≤ M.povmValue (game E P D) MA MB) :
    1 - (16 : ℝ) ^ Fintype.card T * ε ≤ M.povmValue (typedGame E hne P D)
      (fun x => MA (question E false x)) (fun y => MB (question E true y)) := by
  have h := restrict_failure_le_povm M hψ E hE hne P hP hℓ D MA MB
  have hp : 0 ≤ (16 : ℝ) ^ Fintype.card T := pow_nonneg (by norm_num) _
  nlinarith

/-! ## The two values -/

/-- **Detyping in quantum values**: the typed game's `val*` is at least
`1 - 16^{|T|}(1 - val*)` of the detyped game's. -/
theorem quantumValue_typedGame_ge {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) :
    1 - (16 : ℝ) ^ Fintype.card T * (1 - quantumValue (game E P D))
      ≤ quantumValue (typedGame E hne P D) :=
  one_sub_mul_one_sub_iSup_le _ (one_le_pow₀ (by norm_num)) (quantumValue_nonneg _)
    fun S =>
      (restrict_value_ge E hE hne P hP hℓ D S (by linarith)).trans
        (le_ciSup (TensorProductStrategy.bddAbove_range_value _) _)

/-- **Detyping in commuting-operator values**: the typed game's `ω_co` is at least
`1 - 16^{|T|}(1 - ω_co)` of the detyped game's. A commuting-operator strategy for the detyped game
is restricted in its own model (`restrict_povmValue_ge`), and the restriction is a
commuting-operator strategy (`BipartiteModel.povmValue_le_commutingOperatorValue`). -/
theorem commutingOperatorValue_typedGame_ge {T ι A B : Type} [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B] {ℓ : ℕ}
    (E : T → T → Prop) [DecidableRel E] (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → B → Bool) :
    1 - (16 : ℝ) ^ Fintype.card T * (1 - commutingOperatorValue (game E P D))
      ≤ commutingOperatorValue (typedGame E hne P D) :=
  one_sub_mul_one_sub_iSup_le _ (one_le_pow₀ (by norm_num)) (commutingOperatorValue_nonneg _)
    fun S =>
      (restrict_povmValue_ge S.toModel S.toModel_ψ_norm E hE hne P hP hℓ D S.aliceMeas S.bobMeas
        (ε := 1 - S.value (game E P D)) (by rw [S.value_eq_povmValue]; linarith)).trans
        (S.toModel.povmValue_le_commutingOperatorValue S.toModel_ψ_norm _ _ _)

end CL.Detyping

end MIPRE

end
end


