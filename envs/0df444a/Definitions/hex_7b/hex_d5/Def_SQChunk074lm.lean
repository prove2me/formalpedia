-- Prove2me | Definitions.hex_7b.hex_d5.Def_SQChunk074lm
-- name    : SQChunk074lm
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:10:45.498123+00:00
-- url     : https://prove2.me/theorems/7bd51dd2-35ad-52b5-8622-2f96739c0154
-- title:
--   SQChunk074lm
-- statement:
--   SQChunk074lm is the next block chunk after SQChunk074ll in the square-exponent development (chain ...li->lj->lk->ll->lm). Its sole first import is the published SERVER module Definitions.Def_SQChunk074ll (PUBLISHED run528 3rd poll, job d1f9ede4-0574-42bd-bf33-1ac832583ea6, theorem_id 6af3d80d-b863-5eae-93fc-4d7630aede3e, server sha 2a6f63dee33e27ec06cdc92f22fee5bb6dcd9b5539dd7de656ebd09f5f7a6203 recomputed from poll definitions field; server name SQChunk074ll == staged L1 exactly, no fresh-restage/repoint needed). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (waiver ledger: CONFIRMED embed verbatim 075a hb750k L170->preserved sha 7d94ba7c; 075b hb900k L123->LocalPrint.write sha 395739ec; 081a hb550000 L374->parent_ext sha 4de0b572, stripped 6a0e3cc4 KNOWN-BAD; UNNECESSARY drop-line fresh-restage+revalidate OR verbatim+note: 076b hb400k L416->preserved EXOTIC caveat, 076c hb750k L243->preserved + hb500k L499->transform, 076d hb350k L514->controller, 077c hb500k L1027->transfer, 078d hb2000000 L642->paid_round; UNPROVEN 097a hb4000000 L1389->polyInstallable_of_controller record-as-unproven or HOLD never strip/raise; SQ075c+094a universe GATE-ADJUDICATE post-as-is; 085b/095a/096a universe SAFE top-level; comment-prose scrub-candidates 078a/080b/080c/082d(63356915)/079e comment-only scrub requires fresh sha+revalidate). CONDITIONAL notation: local-notation family canary-cleared (SQ074le run516) PASS-WITH-NOTE; lm itself carries SEVEN simple-LHS local notation lines (L12 "I"=>Case F 1 d, L13 "K"=>keyBits d, L45 "I", L46 "keys", L47 "walk", L90 "dest", L91 "shift") — simple string LHS (non-exotic, no per-piece exotic-LHS caveat beyond this note; exotic-LHS caveats apply at their own pieces 076b/076c/077c/078d/079d/079e). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments except the 7 canary-cleared local-notation lines noted above (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth absent); gate528 own-olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lm (3.8s) WALL 6.47s <=120s peakRSS 7343324KiB pinned v4.33.1 shared-cache squareexp sandbox (wave6/squareexp/sandbox; sandbox byte-identical asserted; sandbox-clear 0s bounded cwd-scoped /proc exe-filtered, only own-module oleans deleted), FULL64 recomputed fresh == metadata handoffs/sq074lm-prestage/Def_SQChunk074lm/metadata.json (763a381eb88624de5d4fffef2eb6ea7cdf09d8c18d8d84a684643cf6fd09045e).

import Definitions.hex_6a.hex_f3.Def_SQChunk074ll

set_option autoImplicit false

/-! # Budgeting the selection of a mixer from position profiles -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] (Δ d : ℕ)
local notation "I" => Case F 1 d
local notation "K" => keyBits d

theorem indices_bound : Short (fun i : I => indices i.S i.r i.R Δ) := by
  have h : Base (fun i : I => i.base) := Poly.of_le base_two (fun _ => le_rfl)
  exact h.rate.short.add (short_const (4 * (Template.Encodes.margin Δ) ^ 2))

theorem keys_bound : Short (fun i : I => 2 ^ (K i)) :=
  (height_short.add (short_const 1)).exp_clog

theorem cols_bound : Short (fun i : I => 2 ^ i.T.widthCols) :=
  Case.slots.rate.short.exp_add (short_const (2 ^ 1))

theorem profile_arity : Short (fun i : I =>
    Mixing.arity i.T.widthCols i.height (K i) i.T.profileBits (indices i.S i.r i.R Δ)) :=
  mixer_arity (cols_bound d) (keys_bound d) (indices_bound Δ d) (Case.bits.add counters)

theorem profile_cost : Cost (fun i : I =>
    Mixing.extractionCost i.m i.T.widthCols i.height (K i) i.T.profileBits (indices i.S i.r i.R Δ)
      + Mixing.cost (i.m + i.T.widthCols) i.height (K i) (indices i.S i.r i.R Δ)) :=
  (mixer_extract (cols_bound d) (keys_bound d) (indices_bound Δ d) (Case.bits.add counters)).add
    (mixer_cost (cols_bound d) (keys_bound d) (indices_bound Δ d))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

/-! # Bounds for gathering a reset window -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d
local notation "keys" => keyBits d
local notation "walk" => depth d

theorem pair_budget {A B : I → Format}
    (h : Cost (fun i => (A i).width)) (k : Cost (fun i => (B i).width)) :
    Cost (fun i => ((A i).pair (B i)).width) :=
  (h.add k).mono fun _ => (Format.width_pair ..).le

private theorem vec_budget {A : I → Format} (h : Phase.Case.Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec i.m (A i)).width) :=
  h.hosts.mono fun _ => (Format.width_vec ..).le

private theorem height_budget : Cost (fun i : I => (Format.addr i.height).width) := by
  refine height_short.long.row.cost.mono fun i => ?_
  rw [Format.width_addr]

theorem pair_bound : Cost (fun i : I => (Tile.pair i.T (keys i)).width) :=
  pair_budget d Case.Child.parent.format (pair_budget d (height_budget d) (vec_budget d (stats_bound d).long.row))

theorem window_groups {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Fmt.groups i.m i.T.scheme.d i.a (A i)).width) := by
  have hc : Long (fun i : I => 2 ^ i.T.scheme.d * i.m) := Case.slots.rate.short.long.mul hosts
  refine (Phase.Case.Row.hosts (hc.row.add h.groups)).mono fun i => ?_
  exact (Fmt.width_rows ..).le

private theorem data_budget : Cost (fun i : I => (Mixing.Data i.height (Tile.data i.T) i.m).width) := by
  refine (data_short.blocks.hosts).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem groups_budget : Cost (fun i : I => (Mixing.Groups i.height i.a (Tile.data i.T) i.m).width) := by
  refine (Phase.Case.Row.hosts (Short.groups (tiles.rate.short.mul data_short))).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_vec]

theorem packet_bound : Cost (fun i : I => Tile.packetCost i.T i.a (keys i)) := by
  have h₁ := pair_budget d (height_budget (F := F) d) (data_budget d)
  have h₂ := window_groups d (row_bound (F := F) d)
  exact (((((pair_bound d).scale 10).add (h₁.scale 2)).add (groups_budget d)).add (h₂.scale 2)).add (apply_bound d)

theorem maskCost_bound : Cost (fun i : I => Tile.maskCost i.T (walk i)) := by
  have h : Long (fun i : I => (100 + (i.m + 2 ^ ((i.T.scheme.d + 1) * walk i))) ^ 50) :=
    ((long_const 100).add (hosts.add (walks_bound d).long)).pow 50
  exact Case.Child.parent.format.add (Mixed.long Case.m h)

variable [Fintype F]
local notation "dest" => child P Δ t d
local notation "shift" => expansion P Δ d

theorem carry_blocks {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Format.vec (dest i).scheme.m (.vec (dest i).scheme.h (A i))).width) := by
  have H := child_bound P Δ t d
  refine (H.cost (H.layer h)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

def readCost (i : I) := Beat.accessCost (i.m + i.T.scheme.d) (Tile.volume i.T (dest i) (keys i) (walk i))

theorem windowCost_bound : Cost (fun i : I =>
    Tile.windowCost i.T (dest i) (keys i) (walk i) (shift i) (readCost P Δ t d i)) := by
  have hc : Cost (fun i : I => (Tile.gathered i.T (dest i) (keys i) (walk i)).width) :=
    pair_budget d (pair_bound d) (pair_budget d (vec_budget d (mask_bound d).long.row)
      (window_groups d (history_bound d)))
  have hpre := (((pair_bound d).add (packet_bound d)).add (maskCost_bound d)).add hc
  have hquery := carry_blocks P Δ t d (sample_bound P Δ d)
  have hv : Phase.Case.Row (fun i : I => Tile.volume i.T (dest i) (keys i) (walk i)) :=
    (history_bound d).groups
  have hread := Beat.read_bound 1 d Case.slots.rate.short hv
  have hsteps : Short (fun i : I => walk i + 1) :=
    (tiles.rate.short.of_exp.add (short_const 8)).add (short_const 1)
  exact ((hpre.scale 100).add (hquery.scale 136)).add (hread.left hsteps)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end


