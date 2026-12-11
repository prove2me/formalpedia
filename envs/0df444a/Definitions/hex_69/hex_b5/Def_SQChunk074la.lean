-- Prove2me | Definitions.hex_69.hex_b5.Def_SQChunk074la
-- name    : SQChunk074la
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:16:31.329284+00:00
-- url     : https://prove2.me/theorems/69b57e39-6d8e-5763-bb37-0f5a086301e7
-- title:
--   SQChunk074la
-- statement:
--   SQChunk074la is the next piece after SQChunk074kt in the square-exponent development (blk0 via 074recut of burned 074ha 4c4ea039 job 20a6d562 ERROR 300s gate-428; NEVER post burned 074ko dda1c47b; NEVER post a0d8eef5 L1-to-burned-ko form), verbatim prestage copy with pred-only envelope sole-importing the published SERVER module Definitions.Def_SQChunk074kt (sole L1 SERVER; PUBLISHED run507 1st poll, job 08ef83b3, tid b742a3ef-4665-5abc-b17c-1a66303fcb0a, server sha 77a3263b == posted; SERVER name SQChunk074kt exactly as in kt submit metadata run506). Scoped inventory: no local hypothesis named hb in la, no maxHeartbeats/maxRecDepth line, so no heartbeat waiver is needed or carried (a local hb hypothesis would not be a waiver in any case). Gate order ...074ks(PUBLISHED run506)->074kt(PUBLISHED run507)->074la... one step/run. Formalization Note: Definitions-chunk submission; sole predecessor import Def_SQChunk074kt SERVER; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/axiom absent); gate507 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074la (5.3s) WALL 8.48s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to staged prestage, sha asserted), FULL64 recomputed fresh == prestage metadata handoffs/sq074la-prestage/Def_SQChunk074la/metadata.json (4a7bc9d3). Per wave6/squareexp/report-sq074laprestage.md verbatim prestage, split rejected (private theorems would be invisible across modules).

import Definitions.hex_b7.hex_42.Def_SQChunk074kt

set_option autoImplicit false
/-! unit 3: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat.Rule -/

/-! # Preparation cost with common addresses and short per-block records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat

open Assembly Packing Phase Phase.Case Coloring

variable {F : Type} [Field F] (P : Gadget F) (d : ℕ)
local notation "I" => Case F P.b d

private theorem parcel_bound : Case.Row (fun i : I => parcel i.T i.r) := by
  have hd : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  have hv : Case.Row (fun i : I => 2 ^ i.a * (2 ^ i.n * i.T.count)) :=
    Short.groups (tiles.rate.short.mul counters)
  refine ((long_const 1).row.add ((Long.row (hd.mul (long_const 2))).add hv)).mono fun i => ?_
  simp only [parcel, Group.Parcel, Group.Flags, Format.width_vec, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

private theorem labels_bound : Case.Row (fun i : I => labels i.T i.r) := by
  refine (groupLabels_bound P d).groups.mono fun i => ?_
  rw [labels, Window.LabelSet, Format.width_vec]

private theorem request_bound : Cost (fun i : I => (i.T.Request i.a (b P)).width) :=
  pair_cost P d (format_bound P d) (candidate_bound P d)

private theorem fields_bound :
    Cost (fun i : I => (Window.Fields i.T.scheme i.a i.n (b P)).width) := by
  have hs : Cost (fun i : I => i.T.scheme.format.width) :=
    (format_bound P d).mono fun i => by rw [Template.format, Format.width_pair]; exact Nat.le_add_right ..
  have ht : Cost (fun i : I => (Window.Tags i.T.scheme i.a i.n).width) :=
    (labels_bound P d).hosts.mono fun i => by rw [Window.Tags, Format.width_vec]; exact le_rfl
  exact pair_cost P d hs (pair_cost P d ht (pair_cost P d (colors_bound P d).long.row.cost (candidate_bound P d)))

private theorem patchCost_bound :
    Cost (fun i : I => Group.patchCost i.m i.T.scheme.d i.a i.n i.T.count (parcel i.T i.r)
      (accessCost (i.m + (i.T.scheme.d + 1) * i.n) (parcel i.T i.r))) := by
  have hp := path_factor P d
  have hw := parcel_bound P d
  have patches : Cost (fun i : I => (Group.Patches i.m i.T.scheme.d i.a i.n i.T.count).width) :=
    (groups_cost P d (patch_bound P d)).mono fun i => by rw [Group.Patches, Format.width_vec]
  have loads : Cost (fun i : I => (Format.vec i.m (.vec ((i.T.scheme.d + 1) * i.n)
      (Group.Parcel i.T.scheme.d i.a i.n i.T.count))).width) :=
    (Row.hosts (hw.left hp)).mono fun i => by rw [Format.width_vec, Format.width_vec]; exact le_rfl
  have cost := Mixed.long Case.m (((long_const 100).add (hosts.add hp.long)).pow 220)
  exact (((((groupInput_bound P d).add patches).add loads).add cost).scale 1000).add (gather_bound P.b d hp hw)

private theorem election_bound {c w : I → ℕ} (hc : Short (fun i => 2 ^ c i)) (hw : Short w) :
    Cost (fun i : I => 2 ^ c i * (2 ^ (i.m + i.a) * (100 + w i) ^ 5 +
      (100 + (c i + (w i + (i.m + i.a)))) ^ 42)) := by
  have h := groups_cost P d (((short_const 100).add hw).pow 5)
  have hm : Long (fun i : I => i.m + i.a) := hosts.add Case.groups.rate.short.long
  have h' := ((long_const 100).add (hc.long.of_exp.add (hw.long.add hm))).pow 42
  exact (h.add (Long.row h').cost).left hc

private theorem groupCost_bound :
    Cost (fun i : I => Group.cost (i.m + i.a) ((i.T.scheme.d + 1) * i.n) i.n i.T.count) := by
  have hn : Short (fun i : I => 2 ^ i.n) := tiles.rate.short
  exact ((groups_cost P d ((short_const 1).add (groupArity_bound P d))).scale 100).add
    ((election_bound P d hn hn.of_exp).scale 4)

private theorem light_bound : Cost (fun i : I => i.T.lightCost i.a (b P)) := by
  have hc := colors_bound P d
  have hv := vote_bound P d
  have hr := pollRow_bound P d
  have hp := poll_bound P d
  have polls : Cost (fun i : I => (i.T.Polls i.a (b P)).width) :=
    (groups_cost P d hr).mono fun i => by rw [Template.Polls, Format.width_vec]
  have votes : Cost (fun i : I => (i.T.Votes i.a).width) :=
    (groups_cost P d hv).mono fun i => by rw [Template.Votes, Format.width_vec]
  have ht := groups_cost P d (((short_const 1).add hr).add hv)
  have he := election_bound P d (child_factor P d) ((seat_factor P d).of_exp.add (short_const 1))
  have cost := (((hp.add (polls.scale 2)).scale 4).add ht).add (((votes.scale 3).add he).scale 4)
  have hdr := (cost.add (long_const 1).row.cost).add (Long.row (child_factor P d).long.of_exp).cost
  exact (hdr.add hc.long.row.cost).add ((pair_cost P d hp hc.long.row.cost).scale 40)

theorem prepareCost_bound : Cost (fun i : I => prepareCost P i.T i.r) := by
  have hr := request_bound P d
  have hf := fields_bound P d
  have elected : Cost (fun i : I => (i.T.Elected i.a).width) :=
    (groups_cost P d (groupLabels_bound P d)).mono fun i => by rw [Template.Elected, Format.width_vec]
  have hv := gather_bound P.b d Case.slots.rate.short (labels_bound P d)
  have records := (hf.add (grouped P d (source_bound P d))).scale 100
  have install : Cost (fun i : I => 2 ^ i.m * 2 ^ i.a * 2 ^ i.n * (1 + i.T.tableWidth)) := by
    refine (groups_cost P d (tiles.rate.short.mul ((short_const 1).add (tableWidth_bound P d)))).mono fun i => ?_
    rw [pow_add, mul_assoc]
  have gather := (hv.add records).add install
  have setup := (((hr.add (groupInput_bound P d)).add elected).add hf).scale 200
  have collect := ((setup.add (patchCost_bound P d)).add (groupCost_bound P d)).add gather
  exact ((hr.scale 40).add collect).add (light_bound P d)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


