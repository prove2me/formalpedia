-- Prove2me | solution 1 for GlobalTheory.HoweBridge.irr_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:09:26.463344+00:00
-- url     : https://prove2.me/submissions/a2e901f6-ce2f-4df8-bcf2-85bdb7775036

import Mathlib
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_1b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTransposeInverseStatement
import Definitions.hex_3e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDetStatement
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTrivialRankZeroStatement
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguez

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweBridge
variable {G V V' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.HoweBridge
theorem _root_.solution {π : Representation ℂ G V} (h : π.IsIrreducible) (χ : G →* ℂˣ) :
    (twist π χ).IsIrreducible := by
  let E : Subrepresentation (twist π χ) ≃o Subrepresentation π :=
    { toFun := fun U => ⟨U.toSubmodule, fun g v hv => by
        have h1 := U.toSubmodule.smul_mem (((χ g)⁻¹ : ℂˣ) : ℂ) (U.apply_mem_toSubmodule g hv)
        rwa [twist_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h1⟩
      invFun := fun U => ⟨U.toSubmodule, fun g v hv => by
        rw [twist_apply]
        exact U.toSubmodule.smul_mem _ (U.apply_mem_toSubmodule g hv)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  haveI : IsSimpleOrder (Subrepresentation π) := h
  exact E.isSimpleOrder
end GlobalTheory.HoweBridge
