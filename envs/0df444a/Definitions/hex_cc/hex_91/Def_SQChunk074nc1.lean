-- Prove2me | Definitions.hex_cc.hex_91.Def_SQChunk074nc1
-- name    : SQChunk074nc1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:32:35.438908+00:00
-- url     : https://prove2.me/theorems/cc916c52-42d1-5b0d-a307-21f19db687a2
-- title:
--   SQChunk074nc1
-- statement:
--   SQChunk074nc1 is the first finer recut piece of burned chunk 074nc in the square-exponent development, importing only the published server module Def_SQChunk074kn. It carries decls log_bound(private), spans_bound, history_factor, meter_bound as decl-boundary slices of the burned 074nc body lines15-30, envelope verbatim (sole L1 import + autoImplicit false), per keeper report-sq074ncrepair.md Status: COMPLETE HANDOFF-FINALIZE (handoff dirs byte-identical sandbox copies, FULL64==disk==metadata). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kn (PUBLISHED, run470/471 carry; gate order 074kn->074nc1->074nc2->074nc3->074nd-repointed->074ne->074nf); burned 074nc 02712e00 ERROR 300s run482 NEVER reposted (fresh finer piece, new name/sha); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); gate487 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074nc1 (3.2s) WALL 5.78s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to handoff solution.lean, sha asserted), FULL64 recomputed fresh == keeper metadata.

import Definitions.hex_1e.hex_71.Def_SQChunk074kn

set_option autoImplicit false

/-! # Polynomial description lengths for one wire-saving step -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring
open scoped Classical

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

private theorem log_bound (x y z : ℕ) (h : z ≤ (x + 1) * (1 + y)) :
    Nat.clog 2 z ≤ x + Nat.clog 2 (1 + y) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _))

theorem spans_bound : Base (fun i : I => 2 ^ e Δ i.R) :=
  ((base_const (gain Δ)).mul load).exp_clog

theorem history_factor : Base (fun i : I => 2 ^ i.S.discount * (gain Δ * i.R.load)) :=
  discount.mul ((base_const (gain Δ)).mul load)

theorem meter_bound : Base (fun i : I => (meter i.S Δ i.R).count) := by
  refine (base_const 3).mul (((history_factor P Δ d).add Case.units).mono fun i => ?_)
  exact log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


