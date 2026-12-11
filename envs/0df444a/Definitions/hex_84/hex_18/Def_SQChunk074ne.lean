-- Prove2me | Definitions.hex_84.hex_18.Def_SQChunk074ne
-- name    : SQChunk074ne
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:44:29.026155+00:00
-- url     : https://prove2.me/theorems/841836b3-f63a-5e85-819a-aca1aa7c6361
-- title:
--   SQChunk074ne
-- statement:
--   SQChunk074ne is the next finer piece of burned chunk 074ko in the square-exponent development, importing only the published server module Def_SQChunk074nd (sole L1 SERVER; PUBLISHED run495 1st poll, job f0a605af, tid cc108d6c, server sha a2f27419). It carries decls child_factor,seat_factor,radius_fa... as decl-boundary slices of the burned 074ko body (byte slices asserted programmatically by keeper; metadata FULL64==disk==metadata). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074nd; gate order 074kn->074nc1->074nc2->074nc3->074nd->074ne->074nf; burned 074ko dda1c47b ERROR 300s run476 NEVER reposted (fresh finer piece, new name/sha); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); gate495 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074ne (3.7s) WALL 6.18s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to handoff solution.lean, sha asserted), FULL64 recomputed fresh == keeper metadata. NEVER post burned ko dda1c47b bytes.

import Definitions.hex_cc.hex_10.Def_SQChunk074nd

set_option autoImplicit false

/-! # Widths of the local lookup tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring Window

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem child_factor : Short (fun i : I => 2 ^ (i.n + 1)) :=
  tiles.rate.short.exp_add (short_const (2 ^ 1))

theorem seat_factor : Short (fun i : I => 2 ^ (i.n + i.T.scheme.e)) :=
  tiles.rate.short.exp_add spans.short

theorem radius_factor : Short (fun i : I => 2 ^ (Tile.radius i.T.scheme.d)) :=
  (short_const (2 ^ (Tile.radius d))).mono fun i =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_right i.h.degree 1))

theorem mask_factor : Short (fun i : I => 2 ^ (Tile.radius i.T.scheme.d + (i.n + 1))) :=
  (radius_factor P d).exp_add (child_factor P d)

theorem source_bound : Short (fun i : I => (i.T.Source i.a (b P)).width) := by
  have hn : Short (fun i : I => 2 ^ i.n) := tiles.rate.short
  have he : Short (fun i : I => 2 ^ i.T.scheme.e) := spans.short
  have hd : Short (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short
  have hw := (child_factor P d).of_exp
  have occ := hw.add (he.mul ((short_const 1).add (hd.of_exp.add he.of_exp)))
  have mat := (hn.mul (short_const 1)).add ((hn.mul occ).add (hn.mul (hd.mul hw)))
  refine ((hn.mul Case.bits).add (((seat_factor P d).mul (short_const (b P))).add mat)).mono fun i => ?_
  simp only [Template.Source, Window.Source, Match.Input, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, Format.width_addr (i.T.scheme.h - i.a + 1)]

theorem count_bound : Short (fun i : I => (i.T.WithCount i.a (b P)).width) := by
  refine ((source_bound P d).add (tiles.rate.short.mul counters)).mono fun i => ?_
  rw [Template.WithCount, Format.width_pair, Format.width_vec, Format.width_addr]

theorem pollRow_bound : Short (fun i : I => (i.T.PollRow i.a (b P)).width) := by
  refine ((short_const 1).add (source_bound P d)).mono fun i => ?_
  rw [Template.PollRow, Format.width_pair, Format.width_bit]

theorem side_bound : Short (fun i : I => (Side.Input (i.n + i.T.scheme.e) (b P)).width) := by
  refine ((seat_factor P d).mul (short_const (Side.Entry (b P)).width)).mono fun i => ?_
  rw [Side.Input, Format.width_vec]

theorem markWidth_bound : Short (fun i : I => markWidth P i.T i.r) :=
  (pollRow_bound P d).add (side_bound P d)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


