-- Prove2me | Definitions.hex_06.hex_3c.Def_SQChunk074lg
-- name    : SQChunk074lg
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:50:47.02432+00:00
-- url     : https://prove2.me/theorems/063c7900-4830-5c06-98ca-25c596f2c7fe
-- title:
--   SQChunk074lg
-- statement:
--   SQChunk074lg is the next block chunk after SQChunk074lf in the square-exponent development (chain la->lb->lc->ld->le->lf->lg). Its sole first import is the published SERVER module Definitions.Def_SQChunk074lf (PUBLISHED run518 2nd poll, job 9317d60a-6230-4b58-8925-8a2a1272a36e, theorem_id bdc5b4ed-538a-5580-9514-495092e48839, server sha aae82929 == posted; server name verified from lf submit metadata = SQChunk074lf exactly as staged L1). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (lg carries no maxHeartbeats/maxRecDepth line; lc waiver was lc-body only; 076b/c/d+077c downstream UNNECESSARY/drop-on-restage-or-verbatim-no-waiver note stands, 078d/081a/097a UNPROVEN record-or-HOLD). Local notation x2 (L19/L88) post-as-is per canary PASS-WITH-NOTE adjudication run517 (SQ074le PUBLISHED run516 despite x2 local notation). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments except canary-cleared local notation x2 (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth absent); gate518 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lg (3.8s) WALL 6.33s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox byte-identical, sha asserted; sandbox-clear 0s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/sq074lg-prestage/Def_SQChunk074lg/metadata.json (c6ff6a86).

import Definitions.hex_bd.hex_c5.Def_SQChunk074lf

set_option autoImplicit false

/-!
# Budgeting a common permutation of old blocks

The permutation table itself is computed once, then broadcast.
The work quadratic in the number of block indices fits in the
host budget. Per host the circuit is linear in the number of indices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore

open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] {d : ℕ}
local notation "I" => Case F 1 d

theorem height_short : Short (fun i : I => i.height) :=
  levels.rate.short.mono fun i => i.h.height

theorem four_heights (i : I) : 4 * i.height ≤ i.m := by
  have ha : i.S.h ≤ i.base := by
    unfold Case.base Phase.base
    have := Nat.zero_le (2 ^ i.r)
    have := Nat.zero_le (2 ^ i.S.discount)
    omega
  have hb := (((i.h.height.trans ha).trans i.base_rate).trans i.rate_short).trans
    ((Nat.le_self_pow i.h.positive.ne' i.short).trans i.h.small)
  have hc := i.h.lower
  unfold Case.height Case.m
  omega

theorem data_short : Short (fun i : I => (History.Reset.Tile.data i.T).width) := by
  simpa only [History.Reset.Tile.data, Format.width_pair, Format.width_addr] using
    (Case.bits.add counters : Short (fun i : I => _))

theorem application (h m : ℕ) (A : Format) (hh : h ≤ m) :
    Mixing.applyCost h A m ≤
      2 ^ (m + h) * (100 * (1 + h + A.width) ^ 2 + (100 + (h + A.width)) ^ 8) := by
  let M := 2 ^ m
  let H := 2 ^ h
  let a := A.width
  let p := (100 + (h + a)) ^ 8
  have hM : 0 < M := by unfold M; positivity
  have hH : 0 < H := by unfold H; positivity
  have hm : H ≤ M := Nat.pow_le_pow_right (by decide) hh
  change h + Install.localCost h * (H * h) + (Mixing.Data h A m).width + (Perm h).width +
    (Mixing.Data h A m).width + 2 * (Format.vec m (.pair (.vec h A) (Perm h))).width +
    M * (H * p) + 3 * (Mixing.Data h A m).width ≤ _
  simp only [Mixing.Data, Perm, Format.width_vec, Format.width_pair, Format.width_addr, Install.localCost,
    pow_add, pow_one]
  change h + (2 * h + 8 * (H * 2)) * (H * h) + M * (H * a) + H * h + M * (H * a) + 2 * (M * (H * a + H * h)) +
    M * (H * p) + 3 * (M * (H * a)) ≤ M * H * (100 * (1 + h + a) ^ 2 + p)
  have h₁ := Nat.le_mul_of_pos_left (H * h) hM
  have h₂ := Nat.le_mul_of_pos_left (H * h * h) hM
  have h₃ := Nat.mul_le_mul_right (H * h) hm
  have h₄ := Nat.le_mul_of_pos_left h hH
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

theorem apply_bound (d : ℕ) : Cost (fun i : Case F 1 d =>
    Mixing.applyCost i.height (History.Reset.Tile.data i.T) i.m) := by
  let w (i : Case F 1 d) := (History.Reset.Tile.data i.T).width
  have a : Short (fun i : Case F 1 d => 100 * (1 + i.height + w i) ^ 2 + (100 + (i.height + w i)) ^ 8) :=
    ((short_const 100).mul ((((short_const 1).add height_short).add data_short).pow 2)).add
      (((short_const 100).add (height_short.add data_short)).pow 8)
  exact (Mixed.short Case.m a).mono (fun i => application _ _ _ (by have := four_heights i; omega))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

/-!
# Electing a mixer

All pairwise tests of block indices take place on a single aggregated
array. There are fewer such pairs than host addresses. The only
arithmetic repeated at every block operates on short words.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] {d : ℕ}
local notation "I" => Case F 1 d
variable {g e k s : Case F 1 d → ℕ}

private theorem once (hg : Long g) : Cost (fun i : I => 2 ^ i.height * g i) :=
  (Mixed.long Case.m hg).mono fun i : I => Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by have := four_heights i; omega))

private theorem twice (hg : Long g) : Cost (fun i : I => 2 ^ i.height * (2 ^ i.height * g i)) := by
  refine (Mixed.long Case.m hg).mono fun i : I => ?_
  rw [← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := four_heights i; omega))

private theorem precision (hg : Short g) : Short (fun i : I => Mixing.precision i.height (g i)) :=
  ((short_const 2).mul (height_short.add hg)).add (short_const 1)

variable (he : Short (fun i : Case F 1 d => 2 ^ (e i))) (hk : Short (fun i : Case F 1 d => 2 ^ (k i))) (hg : Short g)

include he hk hg in
theorem mixer_arity (hs : Short s) :
    Short (fun i : I => Mixing.arity (e i) i.height (k i) (s i) (g i)) := by
  have h₁ := (short_const 4).mul (precision hg)
  have h₂ := hs.add (he.mul hg)
  have h₃ := ((short_const 2).add hk.of_exp).add (hk.mul hg)
  refine (h₁.add (h₂.add h₃)).mono fun i : I => ?_
  unfold Mixing.arity
  omega

include hk hg in
private theorem row : Phase.Case.Row (fun i : I => Mixing.rowCost i.height (k i) (g i)) := by
  let p := precision hg
  let a := height_short (F := F) (d := d)
  let x (j) := short_const (F := F) (b := 1) (d := d) j
  have hcorr : Phase.Case.Row (fun i : I => Mixing.corrCost i.height (g i)) :=
    Short.blocks ((((x 1).add hg).add p).add ((((x 2).mul a).add (x 3)).mul
      ((x 1).add ((x 4).mul p))) |>.add (((x 1).add p).add p))
  have small := Long.row (Short.long (hk.mul hg))
  have hp : Phase.Case.Row (fun i : I => Mixing.pairCost i.height (k i) (Mixing.precision i.height (g i)) (g i)) := by
    refine (((p.blocks.add small).add (((Short.blocks (p.add hg)).left hk).scale 2))).mono fun i : I => ?_
    simp only [Mixing.pairCost, pow_add, mul_assoc]
    exact le_rfl
  have hword := p.add hg
  have last := (Short.blocks (((x 1).add hword).add hword)).left hk
  refine (((hcorr.add (small.scale 4)).add (hp.scale 4)).add last).mono fun i : I => ?_
  simp only [Mixing.rowCost, Mixing.wordLength, pow_add, mul_assoc]
  exact le_rfl

include he hk hg in
private theorem test : Cost (fun i : I => Mixing.testCost (i.m + e i) (k i + i.height) (g i) i.height) := by
  let M := hosts.add (Short.long he.of_exp)
  let l := (hg.long.add M)
  let c (n) := short_const (F := F) (b := 1) (d := d) n
  have hc : Cost (fun i : I => Mixing.collectCost (i.m + e i) (k i + i.height) (g i)) := by
    have a := ((c 3).mul hg).add (((c 100).add hg).pow 5)
    refine ((Short.blocks a).expand he |>.left hk).mono fun i : I => ?_
    unfold Mixing.collectCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  have hm : Cost (fun i : I => Mixing.maskCost (k i + i.height) i.height (g i + (i.m + e i))) := by
    refine (((once l).left hk).add (((twice l).left hk).scale (Install.localCost 1))).mono fun i : I => ?_
    unfold Mixing.maskCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  let t := height_short (F := F) (d := d)
  have h₁ := (twice (((long_const 100).add l).pow 5)).left hk
  have h₂ := once (((long_const 100).add (t.long.add (l.add (Short.long (hk.of_exp.add t))))).pow 42)
  refine ((hc.add hm).add (h₁.add h₂)).mono fun i : I => ?_
  unfold Mixing.testCost
  rw [mul_add, pow_add]
  exact le_of_eq (by ac_rfl)

include he hk hg in
theorem mixer_cost : Cost (fun i : I => Mixing.cost (i.m + e i) i.height (k i) (g i)) :=
  ((row hk hg).expand he).add ((test he hk ((precision hg).add hg)).scale 4)

include he hk hg in
theorem mixer_extract (hs : Short s) :
    Cost (fun i : I => Mixing.extractionCost i.m (e i) i.height (k i) (s i) (g i)) := by
  let a := (short_const 1).add (mixer_arity he hk hg hs)
  have hd := Long.row (Short.long (hk.mul hg))
  have h₁ := ((he.long.row.add ((short_const 1).blocks)).mul a)
  have h₂ := ((hd.left he).add (Short.blocks (he.mul hg)))
  have h₃ := Phase.Case.Row.expand (hg.blocks.add hd) he
  refine ((Phase.Case.Row.hosts h₁).add (((Phase.Case.Row.hosts h₂).add (h₃.scale 2)).scale 4)).mono fun i : I => ?_
  change _ + 4 * ((Format.vec i.m (.pair (Mixing.Matrix (e i) (k i) (g i))
    (Mixing.Matrix i.height (e i) (g i)))).width + 2 * (Mixing.Rows _ _ _ _).width) ≤ _
  simp only [Mixing.Matrix, Mixing.Rows, Mixing.Input, Mixing.Num, Format.width_vec, Format.width_pair,
    Format.width_addr, mul_one]
  exact le_rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end


