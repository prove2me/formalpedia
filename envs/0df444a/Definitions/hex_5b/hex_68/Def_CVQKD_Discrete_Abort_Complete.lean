-- Prove2me | Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
-- name    : CVQKD_Discrete_Abort_Complete
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:06.553812+00:00
-- url     : https://prove2.me/theorems/5b68fefe-a72a-5a5e-811a-871dd84ea47f
-- title:
--   Flagged discrete-modulation CVQKD composable security predicate (`DiscreteSecurity`)
-- statement:
--   Defines the composable trace-distance security predicate `CVQKD.Discrete.DiscreteSecurity` for a discrete-modulation CVQKD protocol with constellation $C$, block channel $N$ into Eve's separable Hilbert space $E$, reconciliation code $D$, score test $T$, verification hash family $(w, \mathrm{tag})$, and privacy-amplification hash family $(p, h)$.
--
--   Given the real flagged output $\rho_{\mathrm{real}}$ and the ideal flagged output $\rho_{\mathrm{ideal}}$ (in which only the accepted key is replaced by a uniformly random key while abort branches and all public classical transcripts are preserved), the protocol is $\varepsilon$-secure when
--
--   $$\rho_{\mathrm{real}} \ge 0,\quad \rho_{\mathrm{ideal}} \ge 0,\quad \mathrm{Tr}(\rho_{\mathrm{real}}) = \mathrm{Tr}(\rho_{\mathrm{ideal}}) = 1,\quad \frac{1}{2}\,\|\rho_{\mathrm{real}} - \rho_{\mathrm{ideal}}\|_1 \le \varepsilon.$$
--
--   This definition fixes the exact composable security criterion used by `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security`.
--
--   **Formalization Note:** Extracted verbatim from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Abort/Complete.lean#L40-L52

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_f5.hex_2f.Def_CVQKD_Discrete_Abort_Flagged
import Definitions.hex_04.hex_f9.Def_CVQKD_Discrete_Abort_Refusal
import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

variable (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]

/-- Security of the two literal flagged outputs on Eve and the full
transcripts. Both have total trace one. Only the common accepted key
is replaced by a uniform one in the ideal protocol. -/
def DiscreteSecurity (C : Constellation m) (N : BlockChannel n E)
    (D : Code n m t q) (T : ScoreTest n m l)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)
    (p : F → ℝ) (h : F → RawTargets n → Key) (error : ℝ) : Prop :=
  let B := D.checked T w hw tag
  let L := D.abort T w hw tag
  let real := realOutput B L p h (fullData C N) (sampleMeasure n m)
  let ideal := idealOutput B L p h (fullData C N) (sampleMeasure n m)
  Positive real ∧ Positive ideal ∧ realTrace real = 1 ∧ realTrace ideal = 1 ∧
    (1 / 2 : ℝ) * ‖real - ideal‖ ≤ error

end CVQKD.Discrete


