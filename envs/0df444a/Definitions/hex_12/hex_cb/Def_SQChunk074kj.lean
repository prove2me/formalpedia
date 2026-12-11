-- Prove2me | Definitions.hex_12.hex_cb.Def_SQChunk074kj
-- name    : SQChunk074kj
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:35:03.666004+00:00
-- url     : https://prove2.me/theorems/12cbb7a4-cb9c-503b-8808-dc40729a4c28
-- title:
--   SQChunk074kj
-- statement:
--   SQChunk074kj is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074ki. It bounds the polynomial cost of the new table controls after a host reset in the batch-descent phase. $$\mathrm{reset\_overhead}$$ The unit statement is preserved verbatim from the keeper chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074ki (job b1fc64b0 PUBLISHED run455, tid 537bcc89, server sha 37a1d521); envelope audited sole-import ki with transitive kh/kg chain via ki; body verbatim keeper; maxHeartbeats absent; universe-annotation zero.

import Definitions.hex_53.hex_7b.Def_SQChunk074ki

set_option autoImplicit false

/-! # Polynomial cost of the new table controls after a host reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
open Coloring Assembly History

variable {F : Type} [Field F] [Fintype F] {b d : ℕ}
local notation "I" => Case F b d

theorem reset_overhead {e : I → ℕ} (he : Rate (fun i => 2 ^ (e i))) :
    Rate (fun i => Reset.overhead i.T.scheme (e i)) := by
  have hl : Rate (fun i : I => Dense.used i.T.scheme.ℓ) := by
    simpa only [Dense.used, Nat.add_comm] using (lengths : Rate (fun i : I => _))
  have hk : Rate (fun i : I => 1 + i.T.scheme.k) :=
    (rate_const 1).mono fun i => by rw [i.h.single, Nat.add_zero]
  have hy := he.of_exp.add (rate_const 1)
  have ht := (((he.add he).add (rate_const 1)).pow 3).mul (rate_const 8)
  have hc := ht.mul (rate_const (Nat.clog 2 (Fintype.card F)))
  have hh := (hy.add (he.mul (hk.add (spans.mul hy)))).add hc
  refine (hh.add (he.mul hl)).mono fun i => ?_
  simp only [Reset.overhead, Reset.shapeWidth, Reset.tripleCost, Reset.Addr, B, Fintype.card_sum, Fintype.card_fin]
  rfl

theorem reset_added {n e k : I → ℕ} (hn : Rate n) (he : Rate (fun i => 2 ^ (e i))) (hk : Rate k) :
    Rate (fun i => (Post.headerFmt (n i) (e i) (k i)).width + Reset.overhead i.T.scheme (e i)) := by
  have one := (rate_const 1 : Rate (fun _ : I => _))
  refine ((one.add (he.mul (hk.add (one.add (one.add (hn.add he.of_exp)))))).add
    (reset_overhead he)).mono fun i => ?_
  simp only [Post.headerFmt, Post.field, Format.width_pair, Format.width_vec, Format.width_addr]
  rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
end

/-! # Controlling widths after an expansion of hosts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}
local notation "I" => Case F b d

structure Child (N : I → Template F) (δ : I → ℕ) : Prop where
  extent : ∀ i, (N i).scheme.h ≤ i.height
  allocation : ∀ i, (N i).scheme.m ≤ i.m + δ i
  growth : Short (fun i : I => 2 ^ δ i)
  single : ∀ i, (N i).scheme.k = 0
  spans : Short (fun i : I => 2 ^ (N i).scheme.e)
  neighbors : Short (fun i : I => 2 ^ (N i).scheme.d)
  bits : Short (fun i : I => (N i).scheme.ℓ)
  count : Short (fun i : I => (N i).count)

namespace Child

theorem parent : Child (fun i : I => i.T) (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, short_const 1, fun i : I => i.h.single,
    Case.spans.short, Case.slots.rate.short, Case.bits, counters⟩

theorem names : Long (fun i : I => i.S.e) :=
  ((long_const 3).mul world).mono (fun i : I => i.h.names)

variable {N : Case F b d → Template F} {δ f : Case F b d → ℕ} (H : Child N δ)
include H

theorem layer (h : Short f) : Row (fun i : I => 2 ^ (N i).scheme.h * f i) :=
  h.blocks.mono (fun i : I => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.extent i)))

theorem cost (h : Row f) : Cost (fun i : I => 2 ^ (N i).scheme.m * f i) :=
  (h.expand H.growth).mono
    (fun i : I => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.allocation i)))

theorem address : Long (fun i : I => (N i).scheme.m) :=
  (hosts.add H.growth.long.of_exp).mono H.allocation

theorem format : Cost (fun i : I => (N i).format.width) := by
  have top := Long.row (((H.neighbors.long.mul (H.address.add (long_const 2))).add (long_const 2)))
  have body := H.layer (H.bits.add H.count)
  refine (H.cost (top.add body)).mono fun i : I => ?_
  rw [Template.width]

theorem scheme : Cost (fun i : I => (N i).scheme.format.width) := by
  refine H.format.mono fun i : I => ?_
  rw [Format.width_pair]
  exact Nat.le_add_right ..

theorem row : Row (fun i : I => (Trail.rowFormat (N i).scheme i.S.h i.S.d i.S.e).width) := by
  have body := H.layer (H.spans.mul (lanes.rate.short.add levels.rate.short))
  have head : Row (fun i : I => i.S.d * i.S.e) := Long.row ((lanes.rate.short.long.mul names))
  refine (body.add head).mono fun i : I => ?_
  rw [Trail.width_row, H.single, add_zero, pow_add, mul_assoc]

theorem trail : Cost (fun i : I => (Trail.format (N i).scheme i.S.h i.S.d i.S.e).width) := by
  refine (H.cost H.row).mono fun i : I => ?_
  rw [Trail.width_format]

theorem full : Cost (fun i : I => (i.S.format (N i)).width) := by
  refine (H.format.add H.trail).mono fun i : I => ?_
  rw [Format.width_pair]

theorem sweep : Cost (fun i : I => Snapshot.sweepCost i.S (N i)) := by
  have tags := H.layer (((short_const 1).add H.bits).add H.bits)
  have address := Long.row (((long_const 4).mul (H.neighbors.long.mul H.address)))
  have aux : Cost (fun i : I => (Format.vec (N i).scheme.m (N i).header).width) := by
    refine H.format.mono fun i : I => ?_
    rw [Format.width_pair]
    exact Nat.le_add_left ..
  refine (((H.cost (address.add tags)).add (aux.scale 4)).add (H.trail.scale 4)).mono fun i : I => ?_
  rw [Snapshot.sweepCost, updateCost, Format.width_addr]

end Child
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
end


