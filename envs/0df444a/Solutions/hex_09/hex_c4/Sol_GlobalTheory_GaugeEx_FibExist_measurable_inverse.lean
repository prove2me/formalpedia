-- Prove2me | solution 1 for GlobalTheory.GaugeEx.FibExist.measurable_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:20:52.003824+00:00
-- url     : https://prove2.me/submissions/df776be0-1156-4237-97c4-74ea07f168ec

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Theorems.hex_78.hex_eb.Thm_GlobalTheory_GaugeEx_FibExist_isOpen_isUnit
import Theorems.hex_bd.hex_f0.Thm_GlobalTheory_GaugeEx_FibExist_continuousOn_inverse
import Theorems.hex_6a.hex_15.Thm_GlobalTheory_GaugeEx_FibExist_exists_measurable_eqOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.FibExist
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R]
omit [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
namespace GlobalTheory.GaugeEx.FibExist
theorem _root_.solution (h : IsOpenUnits R) : Measurable (Ring.inverse : R → R) := by
  obtain ⟨g, h1, h2, h3⟩ := exists_measurable_eqOn (0 : R) (isOpen_isUnit h) (continuousOn_inverse h)
  convert h1 using 1
  ext a
  by_cases ha : IsUnit a
  · exact (h2 a ha).symm
  · rw [h3 a ha, Ring.inverse_non_unit a ha]
end GlobalTheory.GaugeEx.FibExist
