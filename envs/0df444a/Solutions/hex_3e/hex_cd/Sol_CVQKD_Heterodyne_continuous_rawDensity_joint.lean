-- Prove2me | solution 1 for CVQKD.Heterodyne.continuous_rawDensity_joint
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:24:29.161481+00:00
-- url     : https://prove2.me/submissions/acdb1c65-11c0-4e84-ad16-6aa1c6d40d64

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_d6.hex_29.Thm_CVQKD_TraceClass_HermitianTC_continuous_sandwichMap_joint

noncomputable section

/-! The literal ordinary heterodyne output density, retaining the entire Eve
Hilbert space and both honest continuous records. Acceptance is subnormalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 800000

theorem solution (n : ℕ) :
    Continuous (fun p : HermitianTC (EveSpace (Occupation (ABModes n)) E) ×
      (Outcome n × Outcome n) => rawDensity n p.1 p.2) := by
  let H := EveSpace (Occupation (ABModes n)) E
  have hb : Continuous (fun p : HermitianTC H × (Outcome n × Outcome n) =>
      eveBra (E := E) (opticalCoherent (recordAmplitude n p.2.1 p.2.2))) :=
    (continuous_opticalBra.comp (continuous_recordAmplitude n)).comp continuous_snd
  have hp : Continuous (fun p : HermitianTC H × (Outcome n × Outcome n) =>
      (eveBra (E := E) (opticalCoherent (recordAmplitude n p.2.1 p.2.2)), p.1)) :=
    hb.prodMk continuous_fst
  have hh := (continuous_sandwichMap_joint (H := H) (G := E)).comp hp
  exact hh.const_smul ((Real.pi ^ (2 * n))⁻¹ : ℝ)
