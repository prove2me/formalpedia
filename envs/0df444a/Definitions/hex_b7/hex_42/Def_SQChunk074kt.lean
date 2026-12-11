-- Prove2me | Definitions.hex_b7.hex_42.Def_SQChunk074kt
-- name    : SQChunk074kt
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:12:43.01594+00:00
-- url     : https://prove2.me/theorems/b742a3ef-4665-5abc-b17c-1a66303fcb0a
-- title:
--   SQChunk074kt
-- statement:
--   SQChunk074kt is the next piece after SQChunk074ks in the square-exponent development (g1 blk33 via 074recut of burned 074ha 4c4ea039 job 20a6d562 ERROR 300s gate-428; NEVER post a0d8eef5 L1-to-burned-ko form; burned 074ko dda1c47b NEVER), verbatim copy of keeper body with pred-only envelope sole-importing the published SERVER module Definitions.Def_SQChunk074ks (sole L1 SERVER; PUBLISHED run506 2nd poll, job 23ebee4a, tid ba250fde-e8da-52c5-9182-0eb11c94852c, server sha 8d997af2 == posted; SERVER name SQChunk074ks exactly as in ks submit metadata run504). Gate order ...074kr(PUBLISHED run504)->074ks(PUBLISHED run506)->074kt... one step/run. Formalization Note: Definitions-chunk submission; sole predecessor import Def_SQChunk074ks SERVER; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; no hb hypothesis waiver needed per prestage metadata); gate506 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074kt (4.1s) WALL 7.14s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to staged prestage, sha asserted), FULL64 recomputed fresh == prestage metadata handoffs/sq074kt-prestage/Def_SQChunk074kt/metadata.json (77a3263b). Per report-sq074ktprestage.md Status COMPLETE verbatim (3 public theorems input_bound/sweepCost_bound/secondCost_bound).

import Definitions.hex_ba.hex_25.Def_SQChunk074ks

set_option autoImplicit false

/-! # Costs of the input, exterior history and scalar sweep of a contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Phase Phase.Case
variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem input_bound : Cost (fun i : I => (In P i.S i.T i.r).width) :=
  pair_cost P d Child.parent.full (candidate_bound P d)

theorem sweepCost_bound :
    Cost (fun i : I => Snapshot.sweepCost i.S (next P i.S i.T i.v i.h.vpos Δ i.R i.a)) :=
  (child_bound P Δ d).sweep

theorem secondCost_bound : Cost (fun i : I => secondCost P i.S i.T i.v i.h.vpos Δ i.R i.r) := by
  have hm : Cost (fun i : I => (Mid P i.S i.T Δ i.r).width) :=
    pair_cost P d (headed_bound P Δ d) Child.current
  have hg := gather_bound (F := F) P.b d Child.parent.neighbors Child.parent.row
  have H := child_bound P Δ d
  have hs := H.gather (c := fun i => accessCost (i.m + i.T.scheme.d) (origin i.S i.T)) hg
  have hk := H.carry (k := fun i => i.T.scheme.d + 1) (A := fun i => Mid P i.S i.T Δ i.r) Child.fan hm
  refine ((((hm.scale 100).add (issueCost_bound P Δ d)).add hs).add hk).mono fun i => ?_
  simp only [secondCost, origin, Case.a, Case.m, Case.height, le_refl]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


