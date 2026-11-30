-- Prove2me | solution 1 for GlobalTheory.DualStepBound.lOneNorm_sub_single_one_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T21:44:15.421882+00:00
-- url     : https://prove2.me/submissions/9103c5eb-1e1c-4f17-863c-241213a13a6d

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorBesselMomentStatement
import Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimateStatement
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_a7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LoweringBound
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_79.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRep
import Definitions.hex_d5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.DualStepBound

theorem solution {n : ℕ} (ν : Fin n → ℤ) (s : Fin n) :
    n1 (ν - Pi.single s 1 : Fin n → ℤ) ≤ n1 ν + 1 := by
  unfold n1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  have h1 : ∑ i ∈ Finset.univ.erase s, ((ν - Pi.single s 1 : Fin n → ℤ) i).natAbs =
      ∑ i ∈ Finset.univ.erase s, (ν i).natAbs :=
    Finset.sum_congr rfl (fun i hi => by simp [Pi.single_apply, Finset.ne_of_mem_erase hi])
  rw [h1]
  have h2 : ((ν - Pi.single s 1 : Fin n → ℤ) s).natAbs ≤ (ν s).natAbs + 1 := by
    simp only [Pi.sub_apply, Pi.single_eq_same]
    have := Int.natAbs_sub_le (ν s) 1
    simpa using this
  omega

