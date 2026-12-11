-- Prove2me | Definitions.hex_06.hex_d5.Def_SQChunk074nc3
-- name    : SQChunk074nc3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:37:44.716346+00:00
-- url     : https://prove2.me/theorems/06d5afc0-d3e7-514a-a2fe-57682653912b
-- title:
--   SQChunk074nc3
-- statement:
--   SQChunk074nc3 is the third finer recut piece of burned chunk 074nc in the square-exponent development, importing only the published server module Def_SQChunk074nc2 (sole L1; PUBLISHED run492 2nd poll, job 5f4e227e, tid ad0aa89c, server sha 152ee9c8). It carries decls overhead_bound (+ private role_bound, replicated log_bound per keeper fidelity note) as decl-boundary slices of the burned 074nc body, envelope verbatim (sole L1 import + autoImplicit false), per keeper metadata (FULL64==disk==metadata). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074nc2; gate order 074kn->074nc1->074nc2->074nc3->074nd-repointed->074ne->074nf; burned 074nc 02712e00 ERROR 300s NEVER reposted (fresh finer piece, new name/sha); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); gate492 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074nc3 (3.2s) WALL 5.65s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to handoff solution.lean, sha asserted), FULL64 recomputed fresh == keeper metadata. NEVER post burned nc 02712e00 bytes.

import Definitions.hex_ad.hex_0a.Def_SQChunk074nc2

set_option autoImplicit false

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring
open scoped Classical

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

private theorem log_bound (x y z : ℕ) (h : z ≤ (x + 1) * (1 + y)) :
    Nat.clog 2 z ≤ x + Nat.clog 2 (1 + y) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _))

private theorem role_bound : Rate (fun i : I => Kind.width i.T.scheme P (i.T.scheme.e + 2)) := by
  have h : Rate (fun i : I => 1 + (Fintype.card (Role P) + 2 ^ (i.T.scheme.e + 2))) :=
    (rate_const 1).add ((rate_const _).add (spans.exp_add (rate_const (2 ^ 2))))
  refine ((h.add (rate_const 1)).clog).mono fun i => ?_
  simp only [Kind.width, Kind.Small, Fintype.card_sum, Fintype.card_fin, Dense.used, i.h.single, pow_zero]
  rfl

theorem overhead_bound : Rate (fun i : I => (book P i.S i.T i.v i.h.vpos).overhead (e Δ i.R)) := by
  have he := (spans_bound P Δ d).rate
  have hs : Rate (fun i : I => 2 ^ (book P i.S i.T i.v i.h.vpos).s) :=
    (spans.exp_add (rate_const (2 ^ 2))).exp_add (rate_const (2 ^ Nat.clog 2 (P.b + 1)))
  have hd : Rate (fun i : I => (book P i.S i.T i.v i.h.vpos).d) := by
    simpa only [book, Book.make, Book.lenBits, Finset.card_singleton] using
      (rate_const (Nat.clog 2 (1 + 3)) : Rate (fun _ : I => _))
  have hr := role_bound P d
  have hl : Rate (fun i : I => Dense.used (i.T.scheme.ℓ + Kind.width i.T.scheme P (i.T.scheme.e + 2))) :=
    (hr.add lengths).mono fun i => log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)
  have hw := (he.mul hd).add (he.mul ((rate_const 1).add
    ((rate_const 0).add (hs.mul ((rate_const 1).add (he.of_exp.add hd))))))
  refine ((hw.add (he.mul hl)).add (he.mul hr)).mono fun i => ?_
  rw [Book.overhead, Post.bookkeeping, Dense.overhead, width_code]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


