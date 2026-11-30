-- Prove2me | solution 1 for GlobalTheory.AdelicUnimod.map_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:30:50.670304+00:00
-- url     : https://prove2.me/submissions/beaeacd4-f7e9-438b-979b-94e1d936318b

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Theorems.hex_cb.hex_36.Thm_GlobalTheory_AdelicUnimod_smul_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AdelicUnimod
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.AdelicUnimod
theorem _root_.solution (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : μ.inv = μ := by
  haveI : μ.inv.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsMulLeftInvariant := inferInstance
      toIsOpenPosMeasure := inferInstance }
  have hc := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  set c : ℝ≥0 := Measure.haarScalarFactor μ.inv μ
  have h1 : (c ^ 2) • μ = (1 : ℝ≥0) • μ := by
    rw [one_smul]
    conv_rhs => rw [← Measure.inv_inv μ, hc, Measure.inv_def, Measure.map_smul, ← Measure.inv_def, hc, smul_smul]
    rw [pow_two]
  rw [hc, (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 (smul_inj h1), one_smul]
end GlobalTheory.AdelicUnimod
