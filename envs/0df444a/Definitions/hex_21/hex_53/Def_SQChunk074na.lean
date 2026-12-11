-- Prove2me | Definitions.hex_21.hex_53.Def_SQChunk074na
-- name    : SQChunk074na
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:22:45.657844+00:00
-- url     : https://prove2.me/theorems/2153c197-121b-5acd-a1ad-573ab211fa8e
-- title:
--   SQChunk074na
-- statement:
--   SQChunk074na is the first finer recut piece of the burned SQ chunk 074km in the OAI square-exponent matrix development, importing only the published server predecessor Def_SQChunk074kl. It carries block 23 (packet_bound, access_bound, gather_bound, read_bound) verbatim from the keeper body modulo envelope; the companion piece SQChunk074nb carries block 24. $$\mathrm{SQChunk074na}$$ Formalization Note: Definitions-chunk submission; predecessor Def_SQChunk074kl PUBLISHED run461 (job 559b53f5, server sha 7e097184); guard scan zero incl comments, maxHeartbeats absent; na+nb bodies byte-exact concat equals burned km body (envelopes stripped); gate467 own olean-deleted rebuild EXIT0 Built 3.2s wall 6s pinned v4.33.1 shared-cache squareexp sandbox. Burned km 5546e2dc (job 238316df ERROR run465) never reposted.

import Definitions.hex_8e.hex_58.Def_SQChunk074kl

set_option autoImplicit false

/-! # Numerical bounds for exchanges with dynamically addressed neighbors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Assembly Packing Phase Phase.Case

variable {F : Type} [Field F] (b d : ℕ)
  {j v : Case F b d → ℕ} (hj : Short (fun i => 2 ^ (j i))) (hv : Case.Row v)
local notation "I" => Case F b d

include hj hv

private theorem packet_bound : Cost (fun i : I => 2 ^ (i.m + j i) * (i.m + j i + v i + 1)) :=
  Row.expand (((Long.row (hosts.add hj.long.of_exp)).add hv).add (long_const 1).row) hj

theorem access_bound : Cost (fun i : I => accessCost (i.m + j i) (v i)) := by
  refine ((packet_bound b d hj hv).scale 1000000).mono fun i => ?_
  rw [accessCost, mul_assoc]

theorem gather_bound : Cost (fun i : I => gatherCost i.m (j i) (v i) (accessCost (i.m + j i) (v i))) := by
  have hi : Long (fun i : I => (100 + (i.m + j i + 3 * i.m + 1)) ^ 200) :=
    ((long_const 100).add (((hosts.add hj.long.of_exp).add ((long_const 3).mul hosts)).add (long_const 1))).pow _
  refine ((((access_bound b d hj hv).scale 4).add ((hi.row.expand hj).scale 4)).add
    ((packet_bound b d hj hv).scale 1100)).mono fun i => ?_
  rw [gatherCost, mul_assoc 1100]

theorem read_bound : Cost (fun i : I => Window.readCost i.m (j i) (v i) (accessCost (i.m + j i) (v i))) :=
  (gather_bound b d hj hv).add ((Row.hosts (((hosts.row.add hv).left hj).add hv)).scale 1000)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


