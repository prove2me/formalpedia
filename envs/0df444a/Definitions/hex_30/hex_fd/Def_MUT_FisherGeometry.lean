-- Prove2me | Definitions.hex_30.hex_fd.Def_MUT_FisherGeometry
-- name    : MUT_FisherGeometry
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:58:23.629677+00:00
-- url     : https://prove2.me/theorems/30fdb1a6-60e6-5040-9973-8192747488b5
-- title:
--   Weighted means and variances for the existing Fisher model
-- statement:
--   Finite weighted means and variances are defined; the strict probability simplex, zero-sum tangent space and Fisher bilinear form are imported unchanged from the existing LeanPool.CencovPetz definition.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), selected and explicitly specified extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact finite-model scope is stated in this proposal; no full-paper formalization is claimed.

import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
import Definitions.hex_fe.hex_bb.Def_LeanPool_CencovPetz_Simplex
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def finiteMean {X : Type} [Fintype X] (p T : X → ℝ) : ℝ := ∑ x, p x * T x
def finiteVariance {X : Type} [Fintype X] (p T : X → ℝ) : ℝ :=
  ∑ x, p x * (T x - finiteMean p T)^2
end MindUploadingTheory


