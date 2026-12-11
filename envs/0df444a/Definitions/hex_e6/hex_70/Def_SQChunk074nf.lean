-- Prove2me | Definitions.hex_e6.hex_70.Def_SQChunk074nf
-- name    : SQChunk074nf
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:48:44.588592+00:00
-- url     : https://prove2.me/theorems/e670c4e0-207b-594a-bfbc-6c0760bad833
-- title:
--   SQChunk074nf
-- statement:
--   SQChunk074nf is the next finer piece of burned chunk 074ko in the square-exponent development, importing only the published server module Def_SQChunk074ne (sole L1 SERVER; PUBLISHED run497 2nd poll, job 0e405365, tid 841836b3-f63a-5e85-819a-aca1aa7c6361, server sha 82ebd6d0). It carries decls pointers_bound,label_bound,mask_bound,word_bound,issueWidth_bound as decl-boundary slices of the burned 074ko body (byte slices asserted programmatically by keeper; metadata FULL64==disk==metadata; concat nc+nd+ne+nf slices == ko body byte-exact). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074ne; gate order 074kn->074nc1->074nc2->074nc3->074nd->074ne->074nf->074kp(repointed); burned 074ko dda1c47b ERROR 300s run476 NEVER reposted (fresh finer piece, new name/sha); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); gate497 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074nf (3.7s) pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to handoff solution.lean, sha asserted), FULL64 recomputed fresh == keeper metadata. NEVER post burned ko dda1c47b bytes.

import Definitions.hex_84.hex_18.Def_SQChunk074ne

set_option autoImplicit false

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring Window

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem pointers_bound : Short (fun i : I => (i.T.Pointers (e Δ i.R)).width) := by
  have hh : Short (fun i : I => i.height) := levels.rate.short.mono fun i => i.h.height
  have hd : Short (fun i : I => i.T.scheme.d + 1) := Case.slots.rate.short.of_exp.add (short_const 1)
  have hp := (short_const 1).add (hd.add (hh.add ((short_const 0).add spans.short.of_exp)))
  refine ((spans_bound P Δ d).rate.short.mul hp).mono fun i => ?_
  simp only [Template.Pointers, Trail.pointer, Format.width_pair, Format.width_vec, Format.width_addr, pow_zero, one_mul]
  rw [i.h.single, Format.width_bit, Format.width_addr (i.T.scheme.d + 1)]

theorem label_bound : Short (fun i : I => (i.T.Label i.a Δ (degreeBound i.S i.T Δ)
    (book P i.S i.T i.v i.h.vpos) (e Δ i.R) (cap P i.S i.T i.v i.h.vpos Δ i.R)
    (meter i.S Δ i.R) (i.T.Pointers (e Δ i.R))).width) := by
  refine ((next_bits P Δ d).add ((meter_bound P Δ d).rate.short.add (pointers_bound P Δ d))).mono fun i => ?_
  rw [Template.Label, Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr]

theorem mask_bound : Short (fun i : I => (Tile.mask i.T.scheme.d i.n
    (i.T.degree i.a Δ (degreeBound i.S i.T Δ))).width) := by
  have h := mask_factor P d
  refine (h.mul ((child_slots P Δ d).rate.short.mul h)).mono fun i => ?_
  simp only [Tile.mask, Format.width_vec]
  rw [Format.width_bit, mul_one]

theorem word_bound : Short (fun i : I => (Tile.word i.T.scheme.d i.a i.n
    (i.T.degree i.a Δ (degreeBound i.S i.T Δ)) (i.T.WithCount i.a (b P))).width) := by
  have h := mask_factor P d
  have hw := (short_const 2).add (groups.rate.short : Short (fun i : I => i.a))
  refine (((hw.add (child_factor P d).of_exp).add (h.mul ((child_slots P Δ d).rate.short.mul h))).add
    ((radius_factor P d).mul (count_bound P d))).mono fun i => ?_
  rw [Tile.width]

theorem issueWidth_bound : Short (fun i : I => issueWidth P i.S i.T i.v i.h.vpos Δ i.R i.r) :=
  (word_bound P Δ d).add (label_bound P Δ d)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


