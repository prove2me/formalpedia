-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.mem_Pol_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:16:10.897063+00:00
-- url     : https://prove2.me/submissions/6ddf503f-07d1-483c-8956-2a98e6c525d0

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution {ι : Type} {r : ℕ} (d : ι → ℕ) (F0 : MvPolynomial (ι × Fin r) O) :
    MvPolynomial.map (algebraMap O (KK O)) F0 ∈ Pol (KK O) r d ↔ F0 ∈ Pol O r d := by
  unfold Pol
  rw [mem_restrictSupport_iff, mem_restrictSupport_iff,
    support_map_of_injective _ (IsFractionRing.injective O (KK O))]
end Formalism.MainNotions.G.Joints.PlaneGramSpan
