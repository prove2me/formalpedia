-- Prove2me | Definitions.hex_0b.hex_02.Def_SQChunk074kk
-- name    : SQChunk074kk
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:40:20.509436+00:00
-- url     : https://prove2.me/theorems/0b02ada9-d42e-581b-93e6-0054ef07da22
-- title:
--   SQChunk074kk
-- statement:
--   SQChunk074kk is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074kj. It bounds the cost of retaining exterior labels after an expansion in the batch-descent phase. $$\mathrm{receipts}$$ The unit statement is preserved verbatim from the keeper chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kj (job dca30afe PUBLISHED run458, tid 12cbb7a4, server sha b0d182a5); envelope audited sole-import kj with transitive ki/kh/kg chain via kj; body verbatim keeper; maxHeartbeats absent; universe-annotation zero.

import Definitions.hex_12.hex_cb.Def_SQChunk074kj

set_option autoImplicit false

/-! # The cost of retaining exterior labels after an expansion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case.Child
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}
local notation "I" => Case F b d
variable {N : Case F b d → Template F} {δ k : Case F b d → ℕ} (H : Child N δ)
  (hk : Short (fun i => 2 ^ k i))

private theorem old_height : Short (fun i : I => i.height) :=
  levels.rate.short.mono (fun i : I => i.h.height)

include H hk

theorem receipts :
    Cost (fun i : I => (Trail.receipts i.T.scheme (N i).scheme (k i) i.S.h i.S.d i.S.e).width) := by
  refine (H.cost (parent.row.left hk)).mono fun i : I => ?_
  rw [Format.width_vec, Format.width_vec]

theorem controls : Cost (fun i : I => (Trail.controls i.T.scheme (N i).scheme (k i)).width) := by
  have len := (((short_const 1).add hk.of_exp).add old_height).add parent.spans.of_exp
  refine (H.cost (H.layer (H.spans.mul len))).mono fun i : I => ?_
  rw [Trail.width_controls, H.single, i.h.single, add_zero, add_zero, pow_add, mul_assoc, mul_assoc]

private theorem execution : Cost (fun i : I => Trail.cost i.T.scheme (N i).scheme (k i) i.S.h i.S.d i.S.d i.S.e) := by
  let w := fun i : I => Trail.addressWidth i.T.scheme (N i).scheme (k i)
  let a := fun i : I => 1 + k i + i.T.scheme.e + (N i).scheme.e
  have wa (i : I) : w i ≤ i.height + a i := by
    unfold w Trail.addressWidth a
    rw [H.single, i.h.single]
    have := H.extent i
    unfold Case.height at *
    omega
  have ha : Short (fun i : I => 2 ^ a i) :=
    (((short_const (2 ^ 1)).exp_add hk).exp_add parent.spans).exp_add H.spans
  have hw : Short w := (old_height.add ha.of_exp).mono wa
  have hw' : Row (fun i : I => 2 ^ w i) := by
    refine ha.blocks.mono fun i : I => ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (wa i)
  have lane := (lanes (F := F) (b := b) (d := d)).rate.short
  have hs := (((((short_const 100).add hw).add (hk.mul (lane.add (short_const 1)))).add
    levels.rate.short).add lane).add lane
  exact H.cost ((hw'.mul (hs.pow 10)).add (Long.row (((Short.long hs).add names).pow 104)))

theorem carry {A : I → Format} (h : Cost (fun i : I => (A i).width)) :
    Cost (fun i : I => Trail.carryCost i.T.scheme (N i).scheme (k i)
      i.S.h i.S.d i.S.d i.S.e (A i) (N i).format) := by
  have feed := (H.receipts hk).add (H.controls hk)
  refine (((h.scale 20).add ((H.format.add feed).scale 16)).add ((execution H hk).scale 4)).mono fun i : I => ?_
  rw [Trail.carryCost, show (Trail.feed _ _ _ _ _ _).width = _ from Format.width_pair ..]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case.Child
end

/-! # Gathering neighboring records without duplicating long addresses per block -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case.Child
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}
local notation "I" => Case F b d

theorem current : Cost (fun i : I => (Trail.source i.T.scheme i.S.h i.S.d i.S.e).width) := by
  refine (parent.scheme.add parent.trail).mono fun i : I => ?_
  rw [Format.width_pair]

private theorem bank : Cost (fun i : I => (Trail.bank i.T.scheme i.S.h i.S.d i.S.e).width) := by
  have h : Long (fun i : I => 2 ^ i.T.scheme.d * i.m) := parent.neighbors.long.mul hosts
  refine (Row.hosts (h.row.add parent.row)).mono fun i : I => ?_
  rw [Format.width_vec, Format.width_pair, Format.width_vec, Format.width_addr]

theorem fan : Short (fun i : I => 2 ^ (i.T.scheme.d + 1)) :=
  parent.neighbors.exp_add (short_const (2 ^ 1))

theorem gather {N : I → Template F} {δ c : I → ℕ} (H : Child N δ)
    (h : Cost (fun i : I => gatherCost i.m i.T.scheme.d (Trail.rowFormat i.T.scheme i.S.h i.S.d i.S.e).width (c i))) :
    Cost (fun i : I => Trail.gatherBound i.T.scheme (N i).scheme i.S.h i.S.d i.S.e
      (Trail.rowFormat i.T.scheme i.S.h i.S.d i.S.e).width (c i)) := by
  have extra := ((current.add bank).add (parent.receipts parent.neighbors)).add (H.receipts fan)
  exact h.add (extra.scale 64)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case.Child
end


