-- Prove2me | Definitions.hex_10.hex_7a.Def_SQChunk074lo
-- name    : SQChunk074lo
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:22:26.255757+00:00
-- url     : https://prove2.me/theorems/107a15a2-c290-5ae6-9d7b-c2819ba82383
-- title:
--   SQChunk074lo
-- statement:
--   SQChunk074lo is the terminal block chunk of the 074 lineage in the square-exponent development (chain ...074ll->074lm->074ln->074lo; no 074oa/074ob successors). Its sole first import is the published SERVER module Definitions.Def_SQChunk074ln (PUBLISHED run531 2nd poll, job 30e0a8db-c12a-4706-9991-c1d4d6f530e0, theorem_id 576b8ab3-d2f9-5213-a468-74b8e80f2d25, server sha b8dd62686aec85136cad40dd71238466bd4162a838afcdaf88169407521c852f recomputed from poll definitions field; server name SQChunk074ln == staged L1 exactly). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (waiver ledger: CONFIRMED embed verbatim 075a hb750k L170->preserved sha 7d94ba7c; 075b hb900k L123->LocalPrint.write sha 395739ec; 081a hb550000 L374->parent_ext sha 4de0b572, stripped 6a0e3cc4 KNOWN-BAD; UNNECESSARY drop-line fresh-restage+revalidate OR verbatim+note: 076b/076c/076d/077c/078d; UNPROVEN 097a hb4000000 L1389->polyInstallable_of_controller record-as-unproven or HOLD never strip/raise; SQ075c+094a universe GATE-ADJUDICATE post-as-is; 085b/095a/096a universe SAFE top-level; comment-prose scrub-candidates 078a/080b/080c/082d(63356915)/079e comment-only scrub requires fresh sha+revalidate). CONDITIONAL notation: local-notation family canary-cleared (SQ074le run516) PASS-WITH-NOTE; lo itself carries TEN simple-LHS local notation lines (L22-26 and L54-58: "I"=>Case F 1 d, "keys"=>keyBits d, "walk"=>depth d, "dest"=>child P delta t d, "shift"=>expansion P delta d) — simple string LHS (non-exotic, no per-piece exotic-LHS caveat beyond this note; exotic-LHS caveats apply at their own pieces 076b/076c/077c/078d/079d/079e). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments except the 10 canary-cleared local-notation lines noted above (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth absent); gate531 own-olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lo (16s) WALL 19.50s <=120s peakRSS 7372220KiB pinned v4.33.1 shared-cache squareexp sandbox (wave6/squareexp/sandbox; sandbox byte-identical asserted; sandbox-clear 0s bounded cwd-scoped /proc exe-filtered, only own-module oleans deleted), FULL64 recomputed fresh == metadata handoffs/sq074lo-prestage/Def_SQChunk074lo/metadata.json (326a60994cd1d5007d826d5e6d623e7bb563dd1ff14cb67d4584917feba9a111).

import Definitions.hex_57.hex_6b.Def_SQChunk074ln

set_option autoImplicit false

/-! # Bounds for the complete dictionary writer -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type}

private theorem graph_le (D : Template F) : (Tile.graph D).width ≤ D.format.width := by
  rw [Template.width]
  simp only [Tile.graph, Neighborhood.Rows, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, ← mul_add]
  apply Nat.mul_le_mul_left
  ring_nf
  omega

variable [Field F] [Fintype F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d
local notation "keys" => keyBits d
local notation "walk" => depth d
local notation "dest" => child P Δ t d
local notation "shift" => expansion P Δ d

theorem graph_bound : Cost (fun i : I => (Tile.graph (dest i)).width) :=
  (child_bound P Δ t d).format.mono (fun i => graph_le (dest i))

theorem whole_bound : Cost (fun i : I => (Tile.whole i.T (dest i)).width) := by
  have H := child_bound P Δ t d
  exact pair_budget d H.format (H.controls (k := fun _ => 0) (short_const 1))

theorem printCost_bound {H : I → ℕ} (hs : Cost H) : Cost (fun i : I =>
    Tile.printCost i.T (dest i) (keys i) (walk i) (shift i) (readCost P Δ t d i) (H i)) := by
  have hd := child_bound P Δ t d
  have hbody := carry_blocks P Δ t d (answer_bound P Δ t d)
  have hj := (pair_budget d (graph_bound P Δ t d) hbody).add ((whole_bound P Δ t d).scale 2)
  have hg := hd.cost (hd.layer ((short_const 1).add (printWidth_bound P Δ t d)))
  have hw := (((pair_bound d).scale 20).add hs).add (windowCost_bound P Δ t d)
  exact (hw.add hg).add (hj.scale 4)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

/-! # Charging relative headers to short records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] [Fintype F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)
local notation "I" => Case F 1 d
local notation "keys" => keyBits d
local notation "walk" => depth d
local notation "dest" => child P Δ t d
local notation "shift" => expansion P Δ d

theorem vertex_bound : Short (fun i : I => (Tile.vertexFormat i.T (dest i) (keys i) (walk i) (shift i)).width) := by
  refine ((short_const 1).add (sample_bound P Δ d)).mono fun i => ?_
  rw [Format.width_pair, Format.width_bit]

theorem suffix_bound : Short (fun i : I => (History.Reset.Child.Suffix i.T.scheme.d (shift i) (dest i).scheme.d).width) := by
  have H := child_bound P Δ t d
  have addr := ((Case.slots.rate.short.of_exp.add (short_const 1)).add H.growth.of_exp)
  refine ((short_const 2).add (H.neighbors.mul ((short_const 2).add addr))).mono fun i => ?_
  simp only [History.Reset.Child.Suffix, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]
  rw [Format.width_addr]

theorem headerWidth_bound : Short (fun i : I => Tile.headerWidth i.T (dest i) (keys i) (walk i) (shift i)) :=
  (vertex_bound P Δ t d).add (suffix_bound P Δ t d)

theorem request_bound : Cost (fun i : I => (Tile.request i.T (dest i) (keys i) (walk i) (shift i)).width) := by
  have nav : Cost (fun i : I => (Neighborhood.Rows i.m i.T.scheme.d).width) := by
    refine (Mixed.long Case.m (Case.slots.rate.short.long.mul hosts)).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have keys' : Cost (fun i : I =>
      (Format.vec (i.m + shift i) (Tile.vertexFormat i.T (dest i) (keys i) (walk i) (shift i))).width) := by
    refine ((vertex_bound P Δ t d).long.row.expand (child_factor P Δ d).rate.short).mono fun i => ?_
    rw [Format.width_vec]
  exact pair_budget d nav keys'

theorem keyCost_bound : Cost (fun i : I =>
    Tile.headerCost i.T (dest i) (keys i) (walk i) (shift i) (readCost P Δ t d i)) := by
  have query := carry_blocks P Δ t d (sample_bound P Δ d)
  have init := (((pair_bound d).add query).add (request_bound P Δ t d)).scale 100
  have gate := ((short_const 1).add (headerWidth_bound P Δ t d))
  exact (init.add (windowCost_bound P Δ t d)).add
    ((Short.long gate).row.expand (child_factor P Δ d).rate.short)

theorem headerCost_bound : Cost (fun i : I =>
    Tile.headerCost i.T (dest i) (keys i) (walk i) (shift i) (readCost P Δ t d i) +
      4 * History.Reset.Child.buildCost i.m i.T.scheme.d (shift i) (dest i).scheme.d) := by
  have old : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  have H := child_bound P Δ t d
  have grow : Long (fun i : I => 2 ^ shift i) := H.growth.long
  have new : Long (fun i : I => 2 ^ (dest i).scheme.d) := H.neighbors.long
  have head := ((long_const 1000).mul grow).mul new
  have tail' := ((long_const 4).add grow.of_exp).add hosts
  have h := Mixed.long Case.m (((head.mul old).mul ((long_const 2).add old.of_exp)).mul tail')
  refine ((keyCost_bound P Δ t d).add (h.scale 4)).mono fun i => ?_
  unfold History.Reset.Child.buildCost
  rw [pow_add, pow_add, pow_add]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end


