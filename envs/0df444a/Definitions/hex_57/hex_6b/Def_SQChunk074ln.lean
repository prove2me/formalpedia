-- Prove2me | Definitions.hex_57.hex_6b.Def_SQChunk074ln
-- name    : SQChunk074ln
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:12:30.028912+00:00
-- url     : https://prove2.me/theorems/576b8ab3-d2f9-5213-a468-74b8e80f2d25
-- title:
--   SQChunk074ln
-- statement:
--   SQChunk074ln is the next block chunk after SQChunk074lm in the square-exponent development (chain ...lk->ll->lm->ln). Its sole first import is the published SERVER module Definitions.Def_SQChunk074lm (PUBLISHED run529 1st poll, job dc8c9fcf-f794-46a6-ac40-983c51690e1a, theorem_id 7bd51dd2-35ad-52b5-8622-2f96739c0154, server sha 763a381eb88624de5d4fffef2eb6ea7cdf09d8c18d8d84a684643cf6fd09045e recomputed from poll definitions field; server name SQChunk074lm == staged L1 exactly, no fresh-restage/repoint needed). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (waiver ledger: CONFIRMED embed verbatim 075a hb750k L170->preserved sha 7d94ba7c; 075b hb900k L123->LocalPrint.write sha 395739ec; 081a hb550000 L374->parent_ext sha 4de0b572, stripped 6a0e3cc4 KNOWN-BAD; UNNECESSARY drop-line fresh-restage+revalidate OR verbatim+note: 076b hb400k, 076c hb750k+hb500k, 076d hb350k, 077c hb500k, 078d hb2000000; UNPROVEN 097a hb4000000 L1389->polyInstallable_of_controller record-as-unproven or HOLD never strip/raise; SQ075c+094a universe GATE-ADJUDICATE post-as-is; 085b/095a/096a universe SAFE top-level; comment-prose scrub-candidates 078a/080b/080c/082d(63356915)/079e comment-only scrub requires fresh sha+revalidate). CONDITIONAL notation: local-notation family canary-cleared (SQ074le run516) PASS-WITH-NOTE; ln itself carries THREE simple-LHS local notation lines (L12 "I"=>Case F 1 d, L13 "K"=>keyBits d, L15 "D"=>digits delta d) — simple string LHS (non-exotic, no per-piece exotic-LHS caveat beyond this note; exotic-LHS caveats apply at their own pieces 076b/076c/077c/078d/079d/079e). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments except the 3 canary-cleared local-notation lines noted above (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth absent); gate529 own-olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074ln (3.8s) WALL 6.60s <=120s peakRSS 7355596KiB pinned v4.33.1 shared-cache squareexp sandbox (wave6/squareexp/sandbox; sandbox byte-identical asserted; sandbox-clear 20s bounded cwd-scoped /proc exe-filtered, only own-module oleans deleted), FULL64 recomputed fresh == metadata handoffs/sq074ln-prestage/Def_SQChunk074ln/metadata.json (b8dd62686aec85136cad40dd71238466bd4162a838afcdaf88169407521c852f).

import Definitions.hex_7b.hex_d5.Def_SQChunk074lm

set_option autoImplicit false

/-! # Cost of accumulating the summaries, propagating depths and electing the mixer -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring Template

variable {F : Type} [Field F] (Δ t d : ℕ)
local notation "I" => Case F 1 d
local notation "K" => keyBits d
private abbrev digits (Δ d : ℕ) (i : Case F 1 d) := indices i.S i.r i.R Δ
local notation "D" => digits Δ d

private theorem counterBits : Short (fun i : I => i.T.CounterBits) :=
  spans.short.of_exp.add (short_const 1)

private theorem headWidth : Short (fun i : I => (Mix.Heads i.T (K i)).width) := by
  refine ((cols_bound d).mul ((short_const 1).add ((short_const 1).add (keys_bound d).of_exp))).mono
    fun i => ?_
  simp only [Mix.Heads, Mixing.Header, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

private theorem windowWidth : Short (fun i : I => (Mix.Window i.T (K i)).width) := by
  have a : Short (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short
  have k := (keys_bound (F := F) d).of_exp
  refine ((short_const 1).add ((a.mul (short_const 2)).add (k.add (a.mul k)))).mono fun i => ?_
  simp only [Mix.Window, Group.Flags, Mixing.Num, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

private theorem summandWidth : Short (fun i : I => (i.T.Summand (D i)).width) := by
  refine ((indices_bound Δ d).add (Case.slots.rate.short.mul (counterBits d))).mono fun i => ?_
  rw [Format.width_pair, Format.width_addr, Format.width_vec, Format.width_addr]

theorem summaryWidth : Short (fun i : I => Mix.arity i.T (K i) (indices i.S i.r i.R Δ)) := by
  have a := ((short_const 3).add (data_short (F := F) (d := d))).add (summandWidth Δ d)
  have b := (a.add ((indices_bound Δ d).add height_short)).add (keys_bound d).of_exp
  exact ((((b.add (windowWidth d)).add (headWidth d)).add (Case.bits.add counters)).add (profile_arity Δ d))

private theorem vecSize {A : I → Format} (h : Phase.Case.Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec i.m (A i)).width) :=
  h.hosts.mono fun _ => (Format.width_vec ..).le

private theorem projectSize {A B : I → Format}
    (h : Cost (fun i => (A i).width)) (j : Cost (fun i => (B i).width)) :
    Cost (fun i => Mix.project (A i) (B i)) :=
  (h.add (j.scale 2)).scale 4

private theorem sourceSize : Cost (fun i : I => (Mix.Sources i.T).width) := by
  refine data_short.blocks.hosts.mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem callWidth : Short (fun i : I => 1 + Mix.arity i.T (K i) (D i)) :=
  (short_const 1).add (summaryWidth Δ d)

private theorem tallySize : Cost (fun i : I => Mix.tallyCost i.T (K i) (D i)) := by
  have hd := (summandWidth (F := F) Δ d).blocks
  have h₁ : Phase.Case.Row (fun i : I => (Mix.Digits i.T (D i)).width) :=
    hd.mono fun _ => (Format.width_vec ..).le
  have h₂ : Phase.Case.Row (fun i : I => (Mix.Split i.T (D i)).width) := by
    refine hd.mono fun i => ?_
    simp only [Mix.Split, Summand, Mixing.Matrix, Mixing.Num, Format.width_pair, Format.width_vec,
      Format.width_addr, mul_add, le_refl]
  have hp := (h₁.add (h₂.scale 2)).scale 4
  have c := counterBits (F := F) d
  have hs := Short.blocks (((short_const 3).mul c).add (((short_const 100).add c).pow 5))
  have ht : Phase.Case.Row (fun i : I => Mixing.collectCost i.height i.T.scheme.d i.T.CounterBits) := by
    refine (hs.left Case.slots.rate.short).mono fun i => ?_
    rw [Mixing.collectCost, mul_assoc]
  have hw := callWidth (F := F) Δ d
  have hb := Short.blocks (((short_const 100).add (indices_bound (F := F) Δ d)).pow 5)
  have hl : Phase.Case.Row (fun i : I => Mix.localCost i.T (K i) (D i)) :=
    (hw.blocks.add hp).add (((hb.scale 4).add hw.long.row).add (ht.scale 4))
  exact (projectSize d Case.Child.parent.format (sourceSize d)).add hl.hosts

private theorem depthSize : Cost (fun i : I => (i.T.Depths (K i)).width) := by
  refine (Mixed.long Case.m (Short.long (keys_bound d).of_exp)).mono fun i => ?_
  rw [Format.width_vec, Format.width_addr]

private theorem netSize : Cost (fun i : I => (i.T.NetworkDepths (K i)).width) :=
  pair_budget d Case.Child.parent.format (depthSize d)

private theorem travelSize : Cost (fun i : I => (Mix.Travel i.T (K i)).width) :=
  pair_budget d (netSize d) (depthSize d)

private theorem nearSize : Cost (fun i : I => i.T.nearCost (K i)) := by
  have hq : Cost (fun i : I => (Format.vec i.T.scheme.d (Perm i.m)).width) := by
    refine ((Mixed.long Case.m hosts).left Case.slots.rate.short).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have h := projectSize d (netSize d) (pair_budget d (depthSize d) hq)
  have v := (hosts.add (keys_bound (F := F) d).long.of_exp).add Case.slots.rate.short.long
  exact h.add ((Mixed.long Case.m (((long_const 100).add v).pow 12)).scale 4)

private theorem gatherSize : Cost (fun i : I => Mix.gatherCost i.T (K i)) := by
  have hn : Cost (fun i : I => (i.T.Next (K i)).width) := by
    refine (Mixed.long Case.m (Case.slots.rate.short.long.mul (keys_bound d).long.of_exp)).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have h := travelSize (F := F) d
  exact (((h.scale 24).add (projectSize d h (netSize d))).add (nearSize d)).add
    (projectSize d (pair_budget d h hn) (vecSize d (windowWidth d).long.row))

private theorem waveSize : Cost (fun i : I => Mix.waveCost i.T (K i) (D i) (i.height - t - i.a)) := by
  have hn : Short (fun i : I => i.height - t - i.a) :=
    height_short.mono (fun i => (Nat.sub_le ..).trans (Nat.sub_le ..))
  have h := (((netSize (F := F) d).scale 24).add (gatherSize d)).add (callWidth Δ d).long.row.hosts
  exact (projectSize d (netSize d) (depthSize d)).add (h.left hn)

private theorem profileSize : Cost (fun i : I => Mix.profileCost i.T (K i) (D i)) := by
  have a := (headWidth (F := F) d).long.row
  have b : Phase.Case.Row (fun i : I => (Mixing.Num i.height i.T.profileBits).width) := by
    refine (Short.blocks (Case.bits.add counters)).mono fun i => ?_
    rw [Format.width_vec, Format.width_addr]
  have sides := pair_budget d (vecSize d a) (vecSize d b)
  have rows : Cost (fun i : I => (i.T.profileShape (K i)).width) :=
    vecSize d ((a.add b).mono (fun _ => (Format.width_pair ..).le))
  have w := callWidth (F := F) Δ d
  have n := netSize (F := F) d
  have h₁ := ((projectSize d n (travelSize d)).add (gatherSize d)).add w.long.row.hosts
  have h₂ := (projectSize d n (sourceSize d)).add w.blocks.hosts
  exact (((n.scale 20).add h₁).add h₂).add (projectSize d sides rows)

theorem summaryCost : Cost (fun i : I =>
    Mix.cost i.T (K i) (indices i.S i.r i.R Δ) (i.height - t - i.a)) := by
  have hs := vecSize d (stats_bound (F := F) d).long.row
  have hf := pair_budget d Case.Child.parent.format hs
  have hb := pair_budget d hf (depthSize d)
  have h := ((Case.Child.parent.format.scale 48).add (tallySize (F := F) Δ d)).add (hf.scale 24)
  have h' := ((h.add (projectSize d hf (netSize d))).add (waveSize Δ t d)).add (hb.scale 20)
  have h'' := (h'.add (projectSize d hb (netSize d))).add (profileSize Δ d)
  refine ((h''.add (profile_cost Δ d)).add (projectSize d hb hs)).mono fun i => ?_
  unfold Mix.cost
  rw [add_assoc _ (Mixing.extractionCost ..)]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end


