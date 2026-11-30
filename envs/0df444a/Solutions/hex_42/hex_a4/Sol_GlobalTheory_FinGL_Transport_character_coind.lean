-- Prove2me | solution 1 for GlobalTheory.FinGL.Transport.character_coind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:47:12.807857+00:00
-- url     : https://prove2.me/submissions/02a768dc-5ec3-426b-a1de-40a5f89aa227

import Mathlib
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport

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
namespace GlobalTheory.FinGL.Transport
theorem _root_.solution {G G' P P' V : Type} [Group G] [Group G'] [Group P] [Group P'] [AddCommGroup V] [Module ℂ V]
    (i : P →* G) (i' : P' →* G') (σ : Representation ℂ P V) (F : G' ≃* G) (f : P' →* P) (hf : Function.Surjective f)
    (hc : ∀ p, F (i' p) = i (f p)) (x : G') :
    (Representation.coind i' (σ.comp f : Representation ℂ P' V)).character x =
      (Representation.coind i σ).character (F x) := by
  let L : Representation.coindV i σ ≃ₗ[ℂ] Representation.coindV i' (σ.comp f : Representation ℂ P' V) :=
    { toFun := fun φ => ⟨fun y => φ.1 (F y), fun p y => by
        show φ.1 (F (i' p * y)) = σ (f p) (φ.1 (F y))
        rw [map_mul, hc]
        exact φ.2 _ _⟩
      invFun := fun φ => ⟨fun y => φ.1 (F.symm y), fun p y => by
        obtain ⟨p', rfl⟩ := hf p
        show φ.1 (F.symm (i (f p') * y)) = σ (f p') (φ.1 (F.symm y))
        rw [map_mul, ← hc, MulEquiv.symm_apply_apply]
        exact φ.2 _ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun φ => Subtype.ext (funext fun y => congrArg φ.1 (F.apply_symm_apply y))
      right_inv := fun φ => Subtype.ext (funext fun y => congrArg φ.1 (F.symm_apply_apply y)) }
  unfold Representation.character
  rw [← LinearMap.trace_conj' _ L]
  congr 1
  refine LinearMap.ext fun φ => Subtype.ext (funext fun y => ?_)
  show φ.1 (y * x) = φ.1 (F.symm (F y * F x))
  rw [← map_mul, MulEquiv.symm_apply_apply]
end GlobalTheory.FinGL.Transport
