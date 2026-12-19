-- Prove2me | solution 1 for CVQKD.Discrete.Tests.field_facts
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:05:49.620524+00:00
-- url     : https://prove2.me/submissions/1c589047-ac46-4809-b28d-7c1544c7c210

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_19.hex_93.Def_CVQKD_Discrete_Protocol_FlagMass
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_c0.hex_46.Def_CVQKD_Discrete_Protocol_Reduction
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_53.hex_5e.Thm_CVQKD_Discrete_closed_recovered_two_mode
import Theorems.hex_42.hex_c7.Thm_CVQKD_Discrete_output_integral

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
variable {C : Constellation m} {M : Mixing m} (P : Tests n m C M) (N : BlockChannel n E)
variable (e : E) (he : ‖e‖ = 1)
open CVQKD.Discrete.Tests

theorem solution (K : ℕ) (x : Joint n (CanonicalCopy n)) :
    Integrable (P.field N e he K x) (sampleMeasure n m) ∧
    (∫ z, realTrace (P.field N e he K x z) ∂sampleMeasure n m) =
      retainedMass P.score (samplingMap C M)
        (recoveryChannel n K (toTC (photonTruncate K (sourceInput C M N))) e)
        (fixedEnsemble n K).unitary x := by
  apply output_integral
  exact (closed_recovered_two_mode P.score P.hs P.matrix _ P.score_disk _
    (photonTruncate_positive K (source_positive C M N)) (photonTruncate_supported K _)
      e he x).1
