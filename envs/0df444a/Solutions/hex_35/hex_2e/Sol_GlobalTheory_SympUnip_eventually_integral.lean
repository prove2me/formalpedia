-- Prove2me | solution 1 for GlobalTheory.SympUnip.eventually_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:46.30526+00:00
-- url     : https://prove2.me/submissions/06f259eb-ee7f-411e-8c1d-39ba27f53302

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_7b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForUnipotentMatrix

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympUnip
open GlobalTheory.SympChange GlobalTheory.AdelicSvNQuad GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SympUnip
theorem _root_.solution (z : Af F) : ∀ᶠ v : Pl F in cofinite, evalV F v z ∈ v.adicCompletionIntegers F := z.2
end GlobalTheory.SympUnip
