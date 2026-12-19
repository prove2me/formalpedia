-- Prove2me | solution 1 for CVQKD.Discrete.output_canonical
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:54:17.152514+00:00
-- url     : https://prove2.me/submissions/f8a004eb-dc3d-47cd-a0be-e1a4d87ad465

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_19.hex_93.Def_CVQKD_Discrete_Protocol_FlagMass
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_01.hex_d2.Thm_CVQKD_Discrete_canonical_sample_sum
import Theorems.hex_e5.hex_e6.Thm_CVQKD_Discrete_output_eq
import Theorems.hex_e4.hex_ee.Thm_CVQKD_Discrete_readDensity_eq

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
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

theorem solution (K : ℕ) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ)
    (e : E) (he : ‖e‖ = 1) :
    outputField T L (recoveryInstrument K hp e he) (fixedEnsemble n K).unitary
      (canonicalInput n K (toTC (photonTruncate K ρ))) =
      fun z => readDensity T L z (photonTruncate K ρ) := by
  funext ⟨y,r⟩
  rw [output_eq,readDensity_eq]
  by_cases hz : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
    apply operator_injective
    change (toTC _).val = (toTC _).val
    rw [map_sum]
    exact congrArg Subtype.val (canonical_sample_sum L (toTC (photonTruncate K ρ))
      (photonTruncate_positive K hp) (photonTruncate_supported K ρ) e he r y)
  · simp [hz]
