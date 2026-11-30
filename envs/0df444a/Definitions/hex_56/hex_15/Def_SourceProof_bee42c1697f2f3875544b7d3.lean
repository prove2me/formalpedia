-- Prove2me | Definitions.hex_56.hex_15.Def_SourceProof_bee42c1697f2f3875544b7d3
-- name    : SourceProof_bee42c1697f2f3875544b7d3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T19:37:25.612812+00:00
-- url     : https://prove2.me/theorems/56155593-39a2-5740-a9d1-4a31b037e8de
-- title:
--   StochLean source theorem: ProbabilityTheory.IsSemimartingale.exists_elementaryIntegralProcess_limit
-- statement:
--   For a semimartingale under the usual filtration hypotheses, elementary integral processes of a UCP-convergent sequence of simple predictable integrands converge in UCP to an adapted process with everywhere càdlàg paths.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Semimartingale/StochasticIntegral/Construction.lean#L32-L43

import Definitions.hex_ca.hex_31.Def_SourceProof_1802507598740e0a76388352
import Definitions.hex_02.hex_c4.Def_SourceProof_260006becf8053b16cb2c165
import Definitions.hex_b4.hex_d6.Def_SourceProof_2cbb2ed1687ae3057f41e0d2
import Definitions.hex_c9.hex_1b.Def_SourceProof_578c5291502c2a4d4272ca3a
import Definitions.hex_c2.hex_01.Def_SourceProof_60b183cce884b1ffa7a599f8
import Definitions.hex_cb.hex_8b.Def_SourceProof_932e1321dcffebeba90e2ea9
import Definitions.hex_9a.hex_22.Def_SourceProof_9f2f3563711c68b81e63664c
import Definitions.hex_09.hex_aa.Def_SourceProof_bae5ae9701ba5ce704cf231a
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.WithTop

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Construction of the Chapter II integral by simple UCP approximation

Density supplies an actual sequence, source continuity makes its elementary
integrals Cauchy, and UCP completeness constructs their adapted cadlag limit.
Linearity and source continuity then prove convergence for every simple
approximation of the same integrand. No integral operator is assumed as data.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ} {X H : ℝ≥0 → Ω → ℝ}

namespace IsSemimartingale
theorem _root_.Prove2MeSourceProof.h_bee42c1697f2f3875544b7d3
    (hX : IsSemimartingale X F P) (hF : F.IsUsual P)
    {S : ℕ → ℝ≥0 → Ω → ℝ} (hS : ∀ n, IsSimplePredictable (S n) F)
    (hu : TendstoUCP P S atTop H) :
    ∃ J : ℝ≥0 → Ω → ℝ, Adapted F J ∧ (∀ ω, IsCadlagPath (J · ω)) ∧
      TendstoUCP P (fun n ↦ (hS n).elementaryIntegralProcess X) atTop J := by
  have hc : ProbabilityTheory.CauchyUCP P (fun n ↦ (hS n).elementaryIntegralProcess X) :=
    (_root_.Prove2MeSourceProof.h_1802507598740e0a76388352 hX) hF hS (_root_.Prove2MeSourceProof.h_260006becf8053b16cb2c165 hu)
  exact (_root_.Prove2MeSourceProof.h_578c5291502c2a4d4272ca3a hc)
    (fun n ↦ (_root_.Prove2MeSourceProof.h_bae5ae9701ba5ce704cf231a (hS n)) (_root_.Prove2MeSourceProof.h_2cbb2ed1687ae3057f41e0d2 hX) hF
      (_root_.Prove2MeSourceProof.h_9f2f3563711c68b81e63664c (_root_.Prove2MeSourceProof.h_60b183cce884b1ffa7a599f8 hX))) hF
    (fun n ↦ (_root_.Prove2MeSourceProof.h_932e1321dcffebeba90e2ea9 (hS n)) (_root_.Prove2MeSourceProof.h_60b183cce884b1ffa7a599f8 hX))
end IsSemimartingale

end ProbabilityTheory


