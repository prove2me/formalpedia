-- Prove2me | solution 1 for CVQKD.Discrete.security_of_jointError
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:31:38.255361+00:00
-- url     : https://prove2.me/submissions/01fcfc5c-612f-423a-8ee5-f9a6a576a032

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_f5.hex_2f.Def_CVQKD_Discrete_Abort_Flagged
import Definitions.hex_04.hex_f9.Def_CVQKD_Discrete_Abort_Refusal
import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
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
import Theorems.hex_71.hex_f9.Thm_CVQKD_Discrete_flagged_distance
import Theorems.hex_ba.hex_ca.Thm_CVQKD_Discrete_flagged_masses
import Theorems.hex_0d.hex_de.Thm_CVQKD_Discrete_flagged_positive
import Theorems.hex_76.hex_66.Thm_CVQKD_Discrete_fullData_mass
import Theorems.hex_12.hex_5b.Thm_CVQKD_Discrete_integrable_fullData

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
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

theorem solution [Nonempty Key] (C : Constellation m) (N : BlockChannel n E)
    (D : Code n m t q) (T : ScoreTest n m l)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) {error : ℝ}
    (hb : jointError p h (rawPair (D.checked T w hw tag) (sampleMeasure n m)
      (fullData C N)) (fun _ : Unit => 0) ≤ error) :
    DiscreteSecurity C N D T w hw tag p h error := by
  let B := D.checked T w hw tag
  let L := D.abort T w hw tag
  have hi := integrable_fullData C N
  have hq : ∀ᵐ z ∂sampleMeasure n m, Positive (fullData C N z) :=
    Eventually.of_forall (fullData_positive C N)
  have hpos := flagged_positive B L p h _ _ hp hi hq
  have htr := flagged_masses B L p h _ _ hp (D.partition T w hw tag) hi hq
  rw [fullData_mass] at htr
  exact ⟨hpos.1,hpos.2,htr.1,htr.2,(flagged_distance B L p h _ _).trans_le hb⟩
