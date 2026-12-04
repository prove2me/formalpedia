-- Prove2me | solution 1 for GlobalTheory.HerrClassMaps.fixed_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:39:14.534874+00:00
-- url     : https://prove2.me/submissions/610f4dd3-7893-4f7b-984d-110cac741afe

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HerrClassMaps
namespace GlobalTheory.HerrClassMaps
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (φ a : M →ₗ[O] M)
    (h : ∀ x, φ (a x) = a (φ x)) (b y : M) (hb : φ b - b = y) (hy : a y = y) :
    φ (a b - b) = a b - b := by
  have : φ b = y + b := by rw [← hb]; abel
  rw [map_sub, h, this, map_add, hy]; abel
end GlobalTheory.HerrClassMaps
