-- Prove2me | Definitions.hex_a8.hex_88.Def_SQChunk074kr
-- name    : SQChunk074kr
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:05:44.272482+00:00
-- url     : https://prove2.me/theorems/a8883349-3dcb-5e3c-ad81-36565212e4d7
-- title:
--   SQChunk074kr
-- statement:
--   SQChunk074kr is the next piece after 074kq in the square-exponent development (074ko-repair lineage), importing only the published server module Def_SQChunk074kq (sole L1 SERVER; PUBLISHED run502 1st poll, job b35a4f6a, tid ea186e59-0580-53e8-9a3e-1d78aecd0653, server sha b4f9a135; SERVER name SQChunk074kq exactly as in kq submit metadata run501). Body verbatim slice of keeper bodies with L1-only envelope import Def_SQChunk074kq (metadata FULL64==disk). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kq; gate order ...074nf->074kp(repointed)->074kq->074kr; burned 074ko dda1c47b ERROR 300s run476 NEVER reposted (NEVER post a0d8eef5 L1-to-burned-ko form); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate502 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074kr (9.2s) WALL 11.90s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to staged prestage, sha asserted; bounded sandbox-clear wait), FULL64 recomputed fresh == keeper metadata handoffs/sq074kr-prestage/Def_SQChunk074kr/metadata.json.

import Definitions.hex_ea.hex_18.Def_SQChunk074kq

set_option autoImplicit false

/-! # Cost of simultaneous history updates with long host addresses -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly Packing Phase Phase.Case Coloring Window

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

private abbrev slot (i : I) := i.T.degree i.a Δ (degreeBound i.S i.T Δ)
private abbrev label (i : I) := i.T.Label i.a Δ (degreeBound i.S i.T Δ)
  (book P i.S i.T i.v i.h.vpos) (e Δ i.R) (cap P i.S i.T i.v i.h.vpos Δ i.R)
  (meter i.S Δ i.R) (i.T.Pointers (e Δ i.R))

theorem pair_cost {A B : I → Format} (h : Cost (fun i => (A i).width)) (k : Cost (fun i => (B i).width)) :
    Cost (fun i => ((A i).pair (B i)).width) :=
  (h.add k).mono fun _ => (Format.width_pair ..).le

private theorem walk_bound : Short (fun i : I => (Walks 8 i.T.scheme.d (i.T.WithCount i.a (b P))).width) := by
  refine ((radius_factor P d).mul (count_bound P d)).mono fun i => ?_
  rw [Walks, Format.width_vec]

private theorem incoming_bound : Cost (fun i : I =>
    (Tile.incoming i.m i.T.scheme.d i.a i.n (slot P Δ d i) (i.T.WithCount i.a (b P))).width) := by
  have masks : Cost (fun i : I => (Format.vec i.m (Tile.mask i.T.scheme.d i.n (slot P Δ d i))).width) := by
    refine (mask_bound P Δ d).long.row.hosts.mono fun i => ?_
    rw [Format.width_vec]
  have h := pair_cost P d masks (grouped P d (walk_bound P d))
  have hb : Cost (fun _ : I => Format.bit.width) := (long_const _).row.cost
  exact pair_cost P d (status_bound P d) (pair_cost P d hb h)

private theorem tile_bound : Cost (fun i : I =>
    Tile.cost i.m i.T.scheme.d i.a i.n (slot P Δ d i) (i.T.WithCount i.a (b P)) (label P Δ d i)) := by
  have h := ((short_const 1).add ((short_const 137).mul (word_bound P Δ d))).add (label_bound P Δ d)
  refine (((incoming_bound P Δ d).scale 4).add (expanded P d (Short.groups h))).mono fun i => ?_
  rw [Tile.cost, mul_assoc]

private theorem bank_bound : Cost (fun i : I => Tile.bankCost i.m i.T.scheme.d i.a i.n (slot P Δ d i)
    (i.T.WithCount i.a (b P)) (walk P i.T i.r) (accessCost (i.m + i.T.scheme.d) (walk P i.T i.r))
    (precision i.S i.T Δ i.r)) := by
  have hp : Long (fun i : I => precision i.S i.T Δ i.r) :=
    ((size_bound P d).add (mask_factor P d).long).add (child_slots P Δ d).rate.short.long
  have hv : Case.Row (fun i : I => walk P i.T i.r) := (walk_bound P d).groups
  have h := Mixed.long Case.m (((long_const 100).add (hosts.add (radius_factor P d).long)).pow 20)
  have k := expanded P d (Long.row (((long_const 100).add hp).pow 40))
  exact (((raw_bound P Δ d).scale 24).add ((h.add k).scale 4)).add
    ((read_bound P.b d Case.slots.rate.short hv).scale 9)

theorem issueCost_bound : Cost (fun i : I => issueCost P i.S i.T i.v i.h.vpos Δ i.R i.r) := by
  have h₀ := headed_bound P Δ d
  have h₁ := pair_cost P d (graph_bound P Δ d) (header_bound P Δ d)
  have h₂ := raw_bound P Δ d
  have h₃ := output_bound P d (label_bound P Δ d)
  have h₄ := pair_cost P d (next_bound P Δ d) (output_bound P d (pointers_bound P Δ d))
  have N := (bank_bound P Δ d).add (tile_bound P Δ d)
  have keep := (h₀.add (h₁.scale 2)).scale 4
  have run := ((h₀.add (h₂.scale 2)).scale 4).add N
  exact ((h₀.scale 20).add (keep.add run)).add (((pair_cost P d h₁ h₃).add (h₄.scale 2)).scale 4)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


