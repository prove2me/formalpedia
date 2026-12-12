-- Prove2me | Definitions.hex_66.hex_b0.Def_MUT_SequentialCertificates
-- name    : MUT_SequentialCertificates
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:10:45.695117+00:00
-- url     : https://prove2.me/theorems/66b0528a-8eb1-5c59-9edb-c440ec3c2159
-- title:
--   Predictable bounded-outcome betting wealth
-- statement:
--   Wealth starts at one and multiplies by 1+bet_n*(X_n-center) each round. Predictability, outcome bounds, conditional means and integrability are explicit theorem conditions.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
open MeasureTheory ProbabilityTheory
noncomputable section
namespace MindUploadingTheory
def certificationWealth {Omega : Type} (X bet : ℕ → Omega → ℝ)
    (center : ℝ) : ℕ → Omega → ℝ
  | 0, _ => 1
  | n+1, w => certificationWealth X bet center n w *
      (1 + bet n w * (X n w - center))
end MindUploadingTheory


