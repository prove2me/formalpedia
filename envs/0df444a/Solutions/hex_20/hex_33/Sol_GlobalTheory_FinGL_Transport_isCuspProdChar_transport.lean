-- Prove2me | solution 1 for GlobalTheory.FinGL.Transport.isCuspProdChar_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:11:02.315837+00:00
-- url     : https://prove2.me/submissions/613864b6-1b85-45ad-b41e-f1aea48fba00

import Mathlib
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Theorems.hex_42.hex_a4.Thm_GlobalTheory_FinGL_Transport_character_coind
import Theorems.hex_54.hex_8b.Thm_GlobalTheory_FinGL_Transport_triMap_surjective
import Theorems.hex_7a.hex_45.Thm_GlobalTheory_FinGL_Transport_isCuspDatum_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Transport
open Formalism.L2.DIV
variable {κ κ' : Type} [Field κ] [Field κ'] {r : ℕ}
namespace GlobalTheory.FinGL.Transport
theorem _root_.solution : ∀ (κ κ' : Type) [Field κ] [Field κ'] (e : κ ≃+* κ') (r : ℕ) (θ : GL (Fin r) κ → ℂ),
    GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.IsCuspProdChar θ → GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.IsCuspProdChar
      (fun x : GL (Fin r) κ' => θ (Matrix.GeneralLinearGroup.map (e.symm : κ' →+* κ) x)) := by
  rintro κ κ' _ _ e r θ ⟨d, b, σ, hσ, hθ⟩
  refine ⟨d, b, σ.comp (triMap (e.symm : κ' →+* κ) b), isCuspDatum_comp e.symm b σ hσ, fun x => ?_⟩
  show θ _ = _
  rw [hθ]
  exact (character_coind _ _ σ (glEquiv e.symm r) _ (triMap_surjective e.symm b) (fun _ => rfl) x).symm
end GlobalTheory.FinGL.Transport
