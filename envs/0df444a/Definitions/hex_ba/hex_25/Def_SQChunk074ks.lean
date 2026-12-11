-- Prove2me | Definitions.hex_ba.hex_25.Def_SQChunk074ks
-- name    : SQChunk074ks
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:08:21.785274+00:00
-- url     : https://prove2.me/theorems/ba250fde-e8da-52c5-9182-0eb11c94852c
-- title:
--   SQChunk074ks
-- statement:
--   SQChunk074ks is the next piece after 074kr in the square-exponent development (074ko-repair lineage), importing only the published server module Def_SQChunk074kr (sole L1 SERVER; PUBLISHED run504 2nd poll, job 0930c1a6, tid a8883349-3dcb-5e3c-ad81-36565212e4d7, server sha f26cf33e; SERVER name SQChunk074kr exactly as in kr submit metadata run502). Body verbatim blk32 of keeper bodies with L1-only envelope import Def_SQChunk074kr (metadata FULL64==disk; ks prestage report wave6/squareexp/report-sq074ksprestage.md Status COMPLETE, landed during run504). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kr; gate order ...074kp(repointed)->074kq->074kr->074ks; burned 074ko dda1c47b ERROR 300s run476 NEVER reposted (NEVER post a0d8eef5 L1-to-burned-ko form); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; local hypothesis named hb is NOT a heartbeat waiver); gate504 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074ks (3.7s) WALL 6.63s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to staged prestage, sha asserted), FULL64 recomputed fresh == keeper metadata handoffs/sq074ks-prestage/Def_SQChunk074ks/metadata.json.

import Definitions.hex_a8.hex_88.Def_SQChunk074kr

set_option autoImplicit false

/-! # Cost of choosing a layout and constructing the common graph masks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly Packing Phase Phase.Case Coloring

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem groupInput_bound : Cost (fun i : I => (i.T.groupInput i.a).width) := by
  have hd : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  have hn := Long.row (hd.mul hosts)
  have hf := Long.row (hd.mul (long_const 2))
  have hv : Case.Row (fun i : I => 2 ^ i.a * (2 ^ i.n * i.T.count)) :=
    Short.groups (tiles.rate.short.mul counters)
  refine (Row.hosts (hn.add ((long_const 1).row.add (hf.add hv)))).mono fun i => ?_
  simp only [Template.groupInput, Group.Input, Fmt.bank, Group.Parcel, Group.Flags, Format.width_vec,
    Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

private theorem childInput_bound : Cost (fun i : I => (Child.Input i.m i.T.scheme.d).width) := by
  have hd : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  refine (Mixed.long Case.m (hd.mul ((long_const 1).add hosts))).mono fun i => ?_
  simp only [Child.Input, Format.width_vec, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

private theorem nav_bound {q : I → ℕ} (h : Short (fun i => 2 ^ (q i))) :
    Cost (fun i : I => i.T.navCost i.a (q i)) := by
  have bits := ((long_const 100).add ((size_bound P d).add h.long)).pow 201
  exact (((format_bound P d).add ((groupInput_bound P d).scale 3)).add
    ((childInput_bound P d).scale 68)).add (expanded P d (Long.row bits))

private theorem childCost_bound : Cost (fun i : I => i.T.childCost i.a Δ (degreeBound i.S i.T Δ)) := by
  have h := format_bound P d
  have s := h.add ((status_bound P d).scale 34)
  exact (((h.scale 5).add s).add (nav_bound P d (child_slots P Δ d).rate.short)).scale 4

private theorem headerCost_bound : Cost (fun i : I => i.T.headerCost i.a Δ (degreeBound i.S i.T Δ)) := by
  have h := format_bound P d
  have s := status_bound P d
  have p := (child_slots P Δ d).rate.short
  have q : Short (fun i : I => 2 ^ (Child.nextWidth i.n Δ i.T.scheme.d)) := by
    refine p.mono fun i => ?_
    simp only [Template.degree, Template.bound, i.h.core, Bool.false_eq_true, ↓reduceIte]
    rfl
  have bits := ((long_const 100).add (((size_bound P d).add p.long).add q.long)).pow 16
  have flags : Cost (fun i : I => (Format.vec (i.T.size i.a)
      (.vec (i.T.degree i.a Δ (degreeBound i.S i.T Δ)) .bit)).width) := by
    refine (expanded P d p.long.row).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_bit, mul_one]
  have h₁ := ((h.scale 5).add (h.add (s.scale 34))).add (h.add (s.scale 2))
  have h₂ := (((h.scale 5).add (nav_bound P d p)).add (nav_bound P d q)).add (expanded P d (Long.row bits))
  have h₃ := (pair_cost P d (pair_cost P d s s) flags).add ((header_bound P Δ d).scale 34)
  exact (((h.scale 5).add h₁).add h₂).add h₃

theorem groups_cost {f : I → ℕ} (hf : Short f) : Cost (fun i : I => 2 ^ (i.m + i.a) * f i) := by
  simpa only [pow_add, mul_assoc] using hf.groups.hosts

private theorem groups_width {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Format.vec (i.m + i.a) (A i)).width) :=
  (groups_cost P d h).mono fun _ => (Format.width_vec ..).le

private theorem entries_bound : Cost (fun i : I => (i.T.Entries i.a (b P)).width) := by
  refine ((seats_bound P d).mul (short_const (Side.Entry (b P)).width)).mono fun i => ?_
  simp only [Template.Entries, Branches.Marked, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rfl

private theorem markCost_bound : Cost (fun i : I => i.T.markCost i.a (b P)) := by
  have p := pollRow_bound P d
  have s := side_bound P d
  have x := ((poll_bound P d).add ((groups_width P d p).scale 2)).scale 4
  have y := groups_cost P d (((short_const 1).add p).add s)
  have z := ((groups_width P d s).add ((entries_bound P d).scale 2)).scale 4
  exact (x.add y).add z

private theorem layoutCost_bound : Cost (fun i : I => i.T.layoutCost i.a (b P) (profile P)) := by
  have hc := seats_bound P d
  have h : Cost (fun i : I => 2 ^ (i.m + i.a + (i.n + i.T.scheme.e))) := by
    refine hc.mono fun i => ?_
    rw [Fintype.card_congr (i.T.seatIndex i.a).symm, Fintype.card_fin]
  have g : Cost (fun i : I => (Side.Input (i.m + i.a + (i.n + i.T.scheme.e)) (b P)).width) :=
    (h.mul (short_const (Side.Entry (b P)).width)).mono fun _ => (Format.width_vec ..).le
  have mark := (markCost_bound P d).add (hc.mul (short_const (Branches.charge (b P))))
  exact (mark.add (((entries_bound P d).add (g.scale 2)).scale 4)).add
    ((h.mul (short_const ((100 + profile P) ^ 8))).scale 4)

private theorem rawCost_bound : Cost (fun i : I =>
    i.T.rawCost i.a (b P) Δ (degreeBound i.S i.T Δ) (profile P)) := by
  have p := poll_bound P d
  have c := counted_bound P d
  have hb : Cost (fun _ : I => Format.bit.width) := (long_const _).row.cost
  have copies := pair_cost P d (format_bound P d) (pair_cost P d p p)
  have fields := pair_cost P d (pair_cost P d (status_bound P d) (graph_bound P Δ d)) (pair_cost P d hb c)
  have x := (p.add (copies.scale 2)).scale 4
  have y := (childCost_bound P Δ d).add ((layoutCost_bound P d).add ((p.add (c.scale 2)).scale 4))
  exact (x.add y).add ((fields.add ((raw_bound P Δ d).scale 2)).scale 4)

theorem headedCost_bound : Cost (fun i : I => headedCost P i.S i.T Δ i.r) := by
  have p := poll_bound P d
  have x := (p.add ((pair_cost P d p (format_bound P d)).scale 2)).scale 4
  exact x.add ((rawCost_bound P Δ d).add ((headerCost_bound P Δ d).scale 4))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


