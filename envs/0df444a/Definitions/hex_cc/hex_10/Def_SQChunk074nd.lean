-- Prove2me | Definitions.hex_cc.hex_10.Def_SQChunk074nd
-- name    : SQChunk074nd
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:39:53.001486+00:00
-- url     : https://prove2.me/theorems/cc108d6c-380b-584c-9744-e341a15d4ffc
-- title:
--   SQChunk074nd
-- statement:
--   SQChunk074nd-repointed is the next finer piece of burned chunk 074nc in the square-exponent development, importing only the published server module Def_SQChunk074nc3 (sole L1; PUBLISHED run494 2nd poll, job 5dc1dca4, tid 06d5afc0, server sha 4d04c794). It carries decls added_bound,bits_bound,next_bits as decl-boundary slices of the burned 074nc body (ONLY L1 repointed 074nc->074nc3 vs staged 074nd, body byte-identical, per keeper metadata FULL64==disk==metadata). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074nc3; gate order 074kn->074nc1->074nc2->074nc3->074nd-repointed->074ne->074nf; burned 074nc 02712e00 ERROR 300s NEVER reposted (fresh finer piece, new name/sha); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); gate494 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074nd (3.2s) WALL 5.89s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to handoff solution.lean, sha asserted), FULL64 recomputed fresh == keeper metadata. NEVER post burned nc 02712e00 bytes.

import Definitions.hex_06.hex_d5.Def_SQChunk074nc3

set_option autoImplicit false

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring
open scoped Classical

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem added_bound : Rate (fun i : I => added P i.S i.T i.v i.h.vpos Δ i.R i.a) := by
  have he := (spans_bound P Δ d).rate
  have hq := (child_slots P Δ d).rate.of_exp
  have hd : Rate (fun i : I => (book P i.S i.T i.v i.h.vpos).d) := by
    simpa only [book, Book.make, Book.lenBits, Finset.card_singleton] using
      (rate_const (Nat.clog 2 (1 + 3)) : Rate (fun _ : I => _))
  have h := (rate_const 1).add (he.mul (hd.add ((rate_const 1).add ((rate_const 1).add (hq.add he.of_exp)))))
  refine (h.add (overhead_bound P Δ d)).mono fun i => ?_
  simp only [added, Post.headerFmt, Post.field, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

theorem bits_bound : ∃ k : ℕ, ∀ i : I,
    (next P i.S i.T i.v i.h.vpos Δ i.R i.a).scheme.ℓ ≤ (1 + i.R.tag) * i.rate ^ k := by
  obtain ⟨k, h⟩ := ((added_bound P Δ d).add (history_factor P Δ d).rate).bound
  refine ⟨k, fun i => ?_⟩
  let t := added P i.S i.T i.v i.h.vpos Δ i.R i.a
  let f := 2 ^ i.S.discount * (gain Δ * i.R.load)
  calc
    _ = t + i.R.tag * f := by
      change (Post.record _ _ _ (.addr _)).width = _
      simp only [t, f, added, cap, Post.record, Post.headerFmt, Format.width_pair, Format.width_addr, add_assoc]
    _ ≤ (1 + i.R.tag) * (t + f) := by simp only [add_mul, mul_add, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (h i)

theorem next_bits : Short (fun i : I => (next P i.S i.T i.v i.h.vpos Δ i.R i.a).scheme.ℓ) := by
  obtain ⟨k, h⟩ := bits_bound P Δ d
  exact (((short_const 1).add tags).mul ((Poly.of_le short_two rate_short).pow k)).mono h


end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


