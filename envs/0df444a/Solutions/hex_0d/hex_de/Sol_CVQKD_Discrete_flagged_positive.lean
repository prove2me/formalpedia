-- Prove2me | solution 1 for CVQKD.Discrete.flagged_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:11.631341+00:00
-- url     : https://prove2.me/submissions/eb2b6809-dcdc-4710-953f-b69dc8f38b0e

import Definitions.hex_f5.hex_2f.Def_CVQKD_Discrete_Abort_Flagged
import Definitions.hex_04.hex_f9.Def_CVQKD_Discrete_Abort_Refusal
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_9e.hex_d3.Thm_CVQKD_Security_correlatedIdeal_positive
import Theorems.hex_87.hex_6f.Thm_CVQKD_Security_pairHash_positive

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
variable {Z A : Type*} [Fintype Z] [Fintype A]
  (B : FiniteClassicalKernel X ((Z × Z) × J)) (L : FiniteClassicalKernel X A)
  (p : F → ℝ) (h : F → Z → Key) (f : X → HermitianTC E) (ν : Measure X)
variable [SeparableSpace E]

theorem solution (hp : ProbabilityWeights p)
    (hi : Integrable f ν) (hq : ∀ᵐ x ∂ν, Positive (f x)) :
    Positive (realOutput B L p h f ν) ∧ Positive (idealOutput B L p h f ν) := by
  constructor
  · apply diagonalAssembly_positive
    rintro (a|i)
    · exact L.mapDensity_positive hi hq a
    · exact (pairHash_positive (h i.1.1) _
        (fun ab => B.mapDensity_positive hi hq (ab,i.2)) i.1.2).smul (hp.1 _)
  · apply diagonalAssembly_positive
    rintro (a|i)
    · exact L.mapDensity_positive hi hq a
    · exact (correlatedIdeal_positive _ (fun ab => pairHash_positive (h i.1.1) _
        (fun zz => B.mapDensity_positive hi hq (zz,i.2)) ab) i.1.2).smul (hp.1 _)
