-- Prove2me | Definitions.hex_6a.hex_f3.Def_SQChunk074ll
-- name    : SQChunk074ll
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:07:03.84263+00:00
-- url     : https://prove2.me/theorems/6af3d80d-b863-5eae-93fc-4d7630aede3e
-- title:
--   SQChunk074ll
-- statement:
--   SQChunk074ll is the next block chunk after SQChunk074lk in the square-exponent development (chain ...li->lj->lk->ll). Its sole first import is the published SERVER module Definitions.Def_SQChunk074lk (PUBLISHED run525 1st poll, job c072a05c-a7e6-4e90-b2fa-3844d2c1e02a, theorem_id 1e4643f5-5095-5876-a219-7a0b5a55bb27, server sha 8e2f8d67 == posted recomputed from poll definitions; server name SQChunk074lk == staged L1 exactly, no repoint). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (waiver ledger: 075a hb750k L170 preserved sha 7d94ba7c CONFIRMED embed verbatim at its turn; 075b hb900k L123 to LocalPrint.write sha 395739ec CONFIRMED embed verbatim; 081a hb550000 to parent_ext CONFIRMED embed verbatim, stripped 6a0e3cc4 KNOWN-BAD; 076b hb400k UNNECESSARY drop-line fresh-restage+revalidate or verbatim no-waiver note, exotic notation-types caveat; 076c hb750k+hb500k UNNECESSARY, exotic caveat; 076d hb350k UNNECESSARY; 077c hb500k UNNECESSARY, exotic caveat; 078d hb2000000 UNNECESSARY, bill0 mild caveat; 078a scrub-candidates comment admit word; 097a hb4000000 UNPROVEN record-or-HOLD; SQ075c universe GATE-ADJUDICATE post-as-is). CONDITIONAL notation: local-notation family canary-cleared (SQ074le run516) PASS-WITH-NOTE; ll itself carries TWO simple-LHS local notation "I" lines (L12/L75), canary-cleared PASS-WITH-NOTE per SQ074le run516 (non-exotic LHS, no per-piece caveat beyond this note). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth absent; local notation present only as the 2 canary-cleared lines noted above); gate525 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074ll (4.6s) WALL 7.23s <=120s peakRSS 7346620KiB pinned v4.33.1 shared-cache squareexp sandbox (wave6/squareexp/sandbox; sandbox byte-identical asserted; sandbox-clear 0s bounded cwd-scoped /proc exe-filtered, only own-module oleans deleted), FULL64 recomputed fresh == metadata handoffs/sq074ll-prestage/Def_SQChunk074ll/metadata.json (2a6f63de).

import Definitions.hex_1e.hex_46.Def_SQChunk074lk

set_option autoImplicit false

/-! # Uniform parameter bounds for a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore

open Packing Assembly Assembly.History Phase Phase.Case Coloring
variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d

theorem spans_bound : Base (fun i : I => 2 ^ e t i.R) :=
  ((base_const (gain t)).mul load).exp_clog

theorem history_factor : Base (fun i : I => 2 ^ i.S.discount * (gain t * i.R.load)) :=
  discount.mul ((base_const (gain t)).mul load)

theorem meter_bound : Base (fun i : I => (meter i.S t i.R).count) := by
  refine (base_const 3).mul (((history_factor t d).add Phase.Case.units).mono fun i => ?_)
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  let n := 2 ^ i.S.discount * (gain t * i.R.load)
  calc
    n * i.S.U + 1 ≤ (n + 1) * (1 + i.S.U) := by simp only [add_mul, mul_add, mul_one, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _)

theorem child_degree (i : I) : Reset.Child.width (degreeBound i.S i.T Δ) Y i.T.full = 2 := by
  simp only [Reset.Child.width, i.h.core, Bool.false_eq_true, ↓reduceIte]

theorem child_factor : Base (fun i : I => 2 ^ Reset.Child.extra P Δ i.n) :=
  tiles.exp_add (base_const (2 ^ Nat.clog 2 (resetPositions P Δ)))

variable [Fintype F]

theorem added_bound (Y : ℕ) : Rate (fun i : I => added i.S i.T Δ t i.R Y) := by
  apply reset_added _ (spans_bound t d).rate
  · simpa only [Reset.Book.lenBits, Finset.card_singleton] using
      (rate_const (Nat.clog 2 (1 + 3)) : Rate (fun _ : I => _))
  · exact (rate_const 2).mono fun i => (child_degree Δ d i).le

theorem bits_bound : ∃ k : ℕ, ∀ i : I,
    (next P i.S i.T i.u Δ t i.R i.a).scheme.ℓ ≤ (1 + i.R.tag) * i.rate ^ k := by
  obtain ⟨k, h⟩ := ((added_bound (F := F) Δ t d Y).add (history_factor t d).rate).bound
  refine ⟨k, fun i => ?_⟩
  let n := added i.S i.T Δ t i.R Y
  let f := 2 ^ i.S.discount * (gain t * i.R.load)
  calc
    _ = n + i.R.tag * f := by
      change (Post.record _ _ _ (.addr _)).width = _
      simp only [n, f, added, book, Reset.Book.make, cap, Post.record, Post.headerFmt, Format.width_pair,
        Format.width_addr, add_assoc]
    _ ≤ (1 + i.R.tag) * (n + f) := by simp only [add_mul, mul_add, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (h i)

theorem child_bound : Case.Child (fun i : I => next P i.S i.T i.u Δ t i.R i.a)
    (fun i => Reset.Child.extra P Δ i.n) := by
  obtain ⟨k, h⟩ := bits_bound P Δ t d
  have hb := (((short_const 1).add tags).mul ((Poly.of_le short_two rate_short).pow k)).mono h
  refine ⟨fun _ => Nat.sub_le .., fun _ => le_rfl, (child_factor P Δ d).rate.short, fun _ => rfl,
    (spans_bound t d).rate.short, ?_, hb, (meter_bound t d).rate.short⟩
  exact (short_const (2 ^ 2)).mono fun i => (congrArg (2^·) (child_degree Δ d i)).le

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

/-! # Width of a local reset decision -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d

abbrev keyBits (i : I) := Nat.clog 2 (i.height + 1)
abbrev depth (i : I) := i.n + 8
abbrev expansion (i : I) := History.Reset.Child.extra P Δ i.n

theorem walks_bound : Short (fun i : I => 2 ^ ((i.T.scheme.d + 1) * depth d i)) := by
  have h : Short (fun i : I => 2 ^ (i.n + 8)) := tiles.rate.short.exp_add (short_const (2 ^ 8))
  refine (h.pow (d + 1)).mono fun i => ?_
  rw [← pow_mul, mul_comm (i.n + 8)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_right i.h.degree 1))

theorem mask_bound : Short (fun i : I => (Tile.coincides i.T.scheme.d (depth d i)).width) := by
  refine ((walks_bound (F := F) d).mul (walks_bound d)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_bit, mul_one]

theorem stats_bound : Short (fun i : I => (i.T.Statistics (keyBits d i)).width) := by
  have hc : Short (fun i : I => i.T.CountBits) :=
    (spans.short.of_exp.add (short_const 1)).add height_short
  refine (((height_short.add (short_const 1)).clog).add (Case.slots.rate.short.mul hc)).mono fun i => ?_
  rw [Format.width_pair, Format.width_vec, Format.width_addr, Format.width_addr]

theorem row_bound : Short (fun i : I => (Tile.row i.T i.a (keyBits d i)).width) := by
  have hf : Short (fun i : I => (Group.Flags i.T.scheme.d).width) := by
    refine (Case.slots.rate.short.mul (short_const 2)).mono fun i => ?_
    rw [Format.width_vec, Format.width_pair, Format.width_bit]
  refine ((stats_bound d).add (hf.add (tiles.rate.short.mul data_short))).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair (Group.Flags _), Format.width_vec (i.T.scheme.h - i.a)]

theorem history_bound :
    Short (fun i : I => (Window.Walks (depth d i) i.T.scheme.d (Tile.row i.T i.a (keyBits d i))).width) := by
  refine ((walks_bound d).mul (row_bound d)).mono fun i => ?_
  rw [Format.width_vec]

theorem sample_bound : Short (fun i : I =>
    (Tile.sample i.T i.a (keyBits d i) (depth d i) (expansion P Δ d i)).width) := by
  have extra := (child_factor P Δ d).rate.short.of_exp
  have start := (short_const 1).add extra
  have end' := (mask_bound (F := F) d).add (history_bound d)
  refine (start.add ((height_short.add Case.groups.rate.short).add end')).mono fun i => ?_
  simp only [Tile.sample, Format.width_pair, Format.width_addr]
  rfl

variable [Fintype F]

abbrev child (i : I) := next P i.S i.T i.u Δ t i.R i.a

theorem answer_bound : Short (fun i : I => (Tile.output i.T (child P Δ t d i)).width) := by
  have h := child_bound P Δ t d
  have s : Short (fun i : I => (Trail.pointer i.T.scheme 0).width) := by
    refine ((short_const 1).add (height_short.add spans.short.of_exp)).mono fun i => ?_
    simp only [Trail.pointer, Format.width_pair, Format.width_addr, i.h.single]
    rw [Format.width_bit, Format.width_addr 0, zero_add, zero_add]
  refine ((h.bits.add h.count).add (h.spans.mul s)).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr,
    Format.width_vec, Format.width_vec, show (child P Δ t d i).scheme.k = 0 from rfl, pow_zero, one_mul]

theorem printWidth_bound : Short (fun i : I =>
    Tile.printWidth i.T (child P Δ t d i) (keyBits d i) (depth d i) (expansion P Δ d i)) :=
  (sample_bound P Δ d).add (answer_bound P Δ t d)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end


