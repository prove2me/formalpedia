-- Prove2me | solution 1 for GlobalTheory.LeviModulus.isClosed_imA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:42:37.389569+00:00
-- url     : https://prove2.me/submissions/9a85e1d0-6a55-429e-9309-6836b8993730

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Theorems.hex_8d.hex_36.Thm_GlobalTheory_LeviModulus_topAE
import Theorems.hex_90.hex_3a.Thm_GlobalTheory_LeviModulus_continuous_cA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
namespace GlobalTheory.LeviModulus
theorem _root_.solution : IsClosed (imA σ : Set (AE F E)) := by
  obtain ⟨h1, -, -, h4⟩ := topAE F E
  haveI := h1
  exact isClosed_eq (continuous_cA σ) continuous_neg
end GlobalTheory.LeviModulus
