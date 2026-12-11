-- Prove2me | Definitions.hex_ad.hex_0a.Def_SQChunk074nc2
-- name    : SQChunk074nc2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:35:49.290229+00:00
-- url     : https://prove2.me/theorems/ad0aa89c-6404-5277-a0d8-54f7f8560fb0
-- title:
--   SQChunk074nc2
-- statement:
--   SQChunk074nc2 is the second finer recut piece of burned chunk 074nc in the square-exponent development, importing only the published server module Def_SQChunk074nc1 (sole L1). It carries decls maxDegree, child_degree, child_slots as decl-boundary slices of the burned 074nc body lines31-40, envelope verbatim (sole L1 import + autoImplicit false), per keeper metadata (FULL64==disk==metadata). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074nc1 (PUBLISHED run490 3rd poll, job ae8c8a27, tid cc916c52, server sha 63d04115); gate order 074kn->074nc1->074nc2->074nc3->074nd-repointed->074ne->074nf; burned 074nc 02712e00 ERROR 300s NEVER reposted (fresh finer piece, new name/sha); FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); gate490 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074nc2 (3.2s) WALL 6.01s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to handoff solution.lean, sha asserted), FULL64 recomputed fresh == keeper metadata.

import Definitions.hex_cc.hex_91.Def_SQChunk074nc1

set_option autoImplicit false

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring
open scoped Classical

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

def maxDegree := (d + Nat.clog 2 ((4 * Δ) ^ 300) + 1) * 3

theorem child_degree (i : I) :
    i.T.degree i.a Δ (degreeBound i.S i.T Δ) ≤ maxDegree Δ d := by
  simp only [Template.degree, Template.bound, i.h.core, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mul_le_mul_right 3 (Nat.add_le_add_right (Nat.add_le_add i.h.degree (min_le_right ..)) 1)

theorem child_slots : Base (fun i : I => 2 ^ i.T.degree i.a Δ (degreeBound i.S i.T Δ)) :=
  (base_const (2 ^ maxDegree Δ d)).mono fun i => Nat.pow_le_pow_right (by decide) (child_degree P Δ d i)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


