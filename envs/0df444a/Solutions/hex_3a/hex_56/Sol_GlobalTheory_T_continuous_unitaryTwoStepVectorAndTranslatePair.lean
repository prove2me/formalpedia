-- Prove2me | solution 1 for GlobalTheory.T.continuous_unitaryTwoStepVectorAndTranslatePair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:34:17.645225+00:00
-- url     : https://prove2.me/submissions/0b6a6e51-31ad-4284-ab92-e001d21d12d2

import Mathlib
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousUnitaryTwoStepVectorAndTranslatePair
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousUnitaryTwoStepVectorAndTranslatePairStatement
import Theorems.hex_e4.hex_60.Thm_GlobalTheory_GaugeEx_continuous_pairOf_joint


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] (M : ℕ) (J : Matrix (Fin (M + 1)) (Fin (M + 1)) E) (B : Matrix (Fin (M + 1)) (Fin M) E), Continuous fun p : (Fin 1 → Fin (M + 1) → R ⊗[F] E) × HA R σ J × (Fin 1 → Fin M → R ⊗[F] E) => pairOf R σ J B p.1 p.2.1 p.2.2 := by
  first | exact @GlobalTheory.GaugeEx.continuous_pairOf_joint | exact GlobalTheory.GaugeEx.continuous_pairOf_joint | (intros; apply GlobalTheory.GaugeEx.continuous_pairOf_joint <;> assumption)
end _root_.GlobalTheory.T
