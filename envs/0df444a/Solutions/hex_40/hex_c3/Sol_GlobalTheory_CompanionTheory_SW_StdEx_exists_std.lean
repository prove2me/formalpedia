-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.StdEx.exists_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:22:40.808125+00:00
-- url     : https://prove2.me/submissions/4dae8ef0-0c29-4f87-b664-c9a4521628f0

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_fa.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsStandardLocalMeasures
import Theorems.hex_78.hex_be.Thm_GlobalTheory_CompanionTheory_SW_StdEx_exists_isStdV
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_CompanionTheory_SW_StdEx_exists_isStdInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.StdEx
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open NumberField.mixedEmbedding
open scoped TensorProduct ENNReal NNReal Matrix
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.StdEx
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F],
    (∃ laminf : Measure (Ainf F), IsStdInf laminf) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ∃ lam : Measure (Fv F v), IsStdV v lam :=
  fun F _ _ => ⟨exists_isStdInf F, exists_isStdV F⟩
end GlobalTheory.CompanionTheory.SW.StdEx
