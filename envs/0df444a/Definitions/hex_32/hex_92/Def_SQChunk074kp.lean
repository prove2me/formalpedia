-- Prove2me | Definitions.hex_32.hex_92.Def_SQChunk074kp
-- name    : SQChunk074kp
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:51:21.733814+00:00
-- url     : https://prove2.me/theorems/3292d01d-c9cf-5248-8b91-79028126b791
-- title:
--   SQChunk074kp
-- statement:
--   SQChunk074kp (repointed) is the next piece after 074nf in the square-exponent development (074ko-repair lineage), importing only the published server module Def_SQChunk074nf (sole L1 SERVER; PUBLISHED run499 2nd poll, job 24c4ca02, tid e670c4e0-207b-594a-bfbc-6c0760bad833, server sha 9a1e453b). Body verbatim from prestaged kp (a0d8eef5) with L1-only repoint Def_SQChunk074ko -> Def_SQChunk074nf (body after line1 byte-identical, asserted by keeper; metadata FULL64==disk==metadata). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074nf; gate order ...074nd->074ne->074nf->074kp(repointed); burned 074ko dda1c47b ERROR 300s run476 NEVER reposted (NEVER post a0d8eef5 L1-to-burned-ko form); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate499 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074kp (3.4s) WALL 6.05s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to repointed handoff, sha asserted; scoped pgrep sandbox-clear), FULL64 recomputed fresh == keeper metadata handoffs/sq074ko-repair/Def_SQChunk074kp-repointed/metadata.json.

import Definitions.hex_e6.hex_70.Def_SQChunk074nf

set_option autoImplicit false

/-! # The next frame of a contraction satisfies the host and block bounds -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Phase Phase.Case
variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem child_bound : Child (fun i : I => next P i.S i.T i.v i.h.vpos Δ i.R i.a)
    (fun i => i.n + 1) :=
  ⟨fun _ => Nat.sub_le .., fun _ => le_rfl, child_factor P d, fun _ => rfl,
    (spans_bound P Δ d).rate.short, (child_slots P Δ d).rate.short,
    next_bits P Δ d, (meter_bound P Δ d).rate.short⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end

/-! # Arity of a grouping and voting table -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat

open Assembly Packing Phase Phase.Case Coloring

variable {F : Type} [Field F] (P : Gadget F) (d : ℕ)
local notation "I" => Case F P.b d

theorem path_factor : Short (fun i : I => 2 ^ ((i.T.scheme.d + 1) * i.n)) := by
  have h : Short (fun i : I => 2 ^ i.n) := tiles.rate.short
  refine (h.pow (d + 1)).mono fun i => ?_
  rw [← pow_mul, mul_comm i.n]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ i.h.degree))

theorem tableWidth_bound : Short (fun i : I => i.T.tableWidth) := by
  have he : Short (fun i : I => 2 ^ i.T.scheme.e) := spans.short
  have hd : Short (fun i : I => i.T.scheme.d) := Case.slots.rate.short.of_exp
  refine (Case.bits.add (he.mul ((short_const 1).add (hd.add he.of_exp)))).mono fun i => ?_
  simp only [Template.tableWidth, Window.Outgoing, Format.width_vec, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

theorem patch_bound : Short (fun i : I => (Group.Patch ((i.T.scheme.d + 1) * i.n) i.n i.T.count).width) := by
  have hp := path_factor P d
  refine ((short_const 1).add (hp.mul ((hp.mul (short_const 2)).add
    (tiles.rate.short.mul counters)))).mono fun i => ?_
  rw [Group.width_patch]

theorem groupLabels_bound : Short (fun i : I => (Group.Labels i.n).width) := by
  refine (tiles.rate.short.mul (child_factor P d).of_exp).mono fun i => ?_
  rw [Group.Labels, Format.width_vec, Format.width_addr]

theorem groupArity_bound : Short (fun i : I => Group.arity ((i.T.scheme.d + 1) * i.n) i.n i.T.count) := by
  have ht : Short (fun i : I => 2 ^ i.n) := tiles.rate.short
  have hw := (child_factor P d).of_exp
  have hs : Short (fun i : I => (Group.Summary i.n).width) :=
    (ht.mul (ht.of_exp.add (ht.mul hw))).mono fun i => by rw [Group.width_summary]
  exact (((patch_bound P d).add hs).add ht.of_exp).add (groupLabels_bound P d)

theorem colors_bound : Short (fun i : I => (i.T.Colors i.a).width) := by
  refine tiles.rate.short.mono fun i => ?_
  rw [Template.Colors, Format.width_vec, Format.width_bit, mul_one]

theorem vote_bound : Short (fun i : I => (i.T.Vote i.a).width) := by
  refine ((child_factor P d).mul ((seat_factor P d).of_exp.add (short_const 1))).mono fun i => ?_
  rw [Template.Vote, Format.width_vec, Format.width_addr]

theorem prepareWidth_bound : Short (fun i : I => i.T.arity i.a (b P)) :=
  (((tableWidth_bound P d).add (groupArity_bound P d)).add
    ((child_factor P d).of_exp.add (colors_bound P d))).add ((pollRow_bound P d).add (vote_bound P d))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


