-- Prove2me | Definitions.hex_ea.hex_18.Def_SQChunk074kq
-- name    : SQChunk074kq
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:00:51.411879+00:00
-- url     : https://prove2.me/theorems/ea186e59-0580-53e8-9a3e-1d78aecd0653
-- title:
--   SQChunk074kq
-- statement:
--   SQChunk074kq is the next piece after 074kp (repointed) in the square-exponent development (074ko-repair lineage), importing only the published server module Def_SQChunk074kp (sole L1 SERVER; PUBLISHED run501 2nd poll, job 63d8f906, tid 3292d01d-c9cf-5248-8b91-79028126b791, server sha 833a9e77; SERVER name SQChunk074kp exactly as in kp submit metadata run499). Body verbatim slice of keeper bodies with L1-only envelope import Def_SQChunk074kp (metadata FULL64==disk). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kp; gate order ...074nf->074kp(repointed)->074kq; burned 074ko dda1c47b ERROR 300s run476 NEVER reposted (NEVER post a0d8eef5 L1-to-burned-ko form); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate501 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074kq (3.3s) WALL 6.25s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to staged prestage, sha asserted; bounded sandbox-clear wait for concurrent SQ lane), FULL64 recomputed fresh == keeper metadata handoffs/sq074kp-prestage/Def_SQChunk074kq/metadata.json.

import Definitions.hex_32.hex_92.Def_SQChunk074kp

set_option autoImplicit false

/-! # Common graph widths and charge per occupied block -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring Window

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem size_bound : Long (fun i : I => i.T.size i.a) :=
  hosts.add (child_factor P d).long.of_exp

theorem expanded {f : I → ℕ} (h : Case.Row f) : Cost (fun i : I => 2 ^ (i.T.size i.a) * f i) :=
  h.expand (child_factor P d)

theorem format_bound : Cost (fun i : I => i.T.format.width) := Case.Child.parent.format

theorem next_bound : Cost (fun i : I => (next P i.S i.T i.v i.h.vpos Δ i.R i.a).format.width) :=
  (child_bound P Δ d).format

theorem grouped {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Fmt.groups i.m i.T.scheme.d i.a (A i)).width) := by
  have hc : Long (fun i : I => 2 ^ i.T.scheme.d * i.m) := Case.slots.rate.short.long.mul hosts
  refine (Row.hosts (hc.row.add h.groups)).mono fun i => ?_
  exact le_of_eq (Fmt.width_rows _ _ _ _)

theorem counted_bound : Cost (fun i : I => (i.T.Counted i.a (b P)).width) :=
  grouped P d (count_bound P d)

theorem poll_bound : Cost (fun i : I => (i.T.Poll i.a (b P)).width) := by
  refine ((format_bound P d).add (grouped P d (source_bound P d))).mono fun i => ?_
  rw [Template.Poll, Format.width_pair]

theorem seats_bound : Cost (fun i : I => Fintype.card (i.T.Slots i.a)) := by
  refine (seat_factor P d).groups.hosts.mono fun i => ?_
  rw [Fintype.card_congr (i.T.seatIndex i.a).symm, Fintype.card_fin, pow_add, pow_add, mul_assoc]

theorem candidate_bound : Cost (fun i : I => (i.T.Candidate i.a (b P)).width) := by
  refine ((seats_bound P d).mul (short_const (b P))).mono fun i => ?_
  simp only [Template.Candidate, Branches.format, Fmt.width_pi, Format.width_addr, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rfl

theorem status_bound : Cost (fun i : I => (i.T.Status i.a).width) := by
  refine (expanded P d (long_const 1).row).mono fun i => ?_
  rw [Template.Status, Format.width_vec, Format.width_bit]

theorem graph_bound : Cost (fun i : I => (i.T.Graph i.a Δ (degreeBound i.S i.T Δ)).width) := by
  have h := (child_slots P Δ d).rate.short.long.mul (size_bound P d)
  refine (expanded P d (Long.row h)).mono fun i => ?_
  rw [Template.Graph, Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr]

theorem header_bound : Cost (fun i : I => (i.T.ChildHeader i.a Δ (degreeBound i.S i.T Δ)).width) := by
  have h := (long_const 2).add ((child_slots P Δ d).rate.short.long.mul (long_const 2))
  refine (expanded P d (Long.row h)).mono fun i => ?_
  simp only [Template.ChildHeader, Group.Flags, Format.width_vec, Format.width_pair]
  rw [Format.width_bit]

theorem raw_bound : Cost (fun i : I => (i.T.Raw i.a (b P) Δ (degreeBound i.S i.T Δ)).width) := by
  have hb : Cost (fun _ : I => Format.bit.width) := (long_const _).row.cost
  refine ((status_bound P d).add (hb.add ((graph_bound P Δ d).add (counted_bound P d)))).mono fun i => ?_
  rw [Template.Raw, Tile.raw, Format.width_pair, Format.width_pair, Format.width_pair]

theorem headed_bound : Cost (fun i : I => (i.T.Headed i.a (b P) Δ (degreeBound i.S i.T Δ)).width) := by
  refine ((raw_bound P Δ d).add (header_bound P Δ d)).mono fun i => ?_
  rw [Template.Headed, Format.width_pair]

theorem output_bound {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Tile.output i.m i.a i.n (A i)).width) := by
  refine (expanded P d h.groups).mono fun i => ?_
  rw [Tile.output, Format.width_vec, Format.width_vec]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


