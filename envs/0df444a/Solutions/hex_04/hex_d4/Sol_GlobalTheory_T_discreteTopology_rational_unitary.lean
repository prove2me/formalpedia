-- Prove2me | solution 1 for GlobalTheory.T.discreteTopology_rational_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:31:59.711367+00:00
-- url     : https://prove2.me/submissions/d2ba0ab9-e56d-46a8-9afc-6c85cd4121c9

import Mathlib
import Definitions.hex_84.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitary
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fd.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitaryStatement
import Theorems.hex_84.hex_de.Thm_GlobalTheory_RatUDiscrete_discreteTopology_ratU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E), DiscreteTopology (ratU σ J) := by
  first | exact @GlobalTheory.RatUDiscrete.discreteTopology_ratU | exact GlobalTheory.RatUDiscrete.discreteTopology_ratU | (intros; apply GlobalTheory.RatUDiscrete.discreteTopology_ratU <;> assumption)
end _root_.GlobalTheory.T
