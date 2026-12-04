-- Prove2me | solution 1 for GlobalTheory.EulerTw.pairTw_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:32:35.395203+00:00
-- url     : https://prove2.me/submissions/73628762-5765-42d3-8d25-4f3b201e8d55

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_a3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw
namespace GlobalTheory.EulerTw
theorem _root_.solution {G₁ G₂ : Type} [Group G₁] [Group G₂] (θ₁ : G₂ →* G₁) (θ₂ : G₁ →* G₂) (y : G₁ × G₂) :
    pairTw θ₁ θ₂ y = (θ₁ y.2, θ₂ y.1) := rfl
end GlobalTheory.EulerTw
