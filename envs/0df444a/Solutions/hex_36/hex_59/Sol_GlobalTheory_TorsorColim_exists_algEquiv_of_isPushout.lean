-- Prove2me | solution 1 for GlobalTheory.TorsorColim.exists_algEquiv_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:26:43.025377+00:00
-- url     : https://prove2.me/submissions/790b94d8-fd25-410e-8880-b33b33d7b20d

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_7b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFiltered

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim
namespace GlobalTheory.TorsorColim
theorem _root_.solution {R C B D : Type} [CommRing R] [CommRing C] [CommRing B]
    [CommRing D] [Algebra R C] [Algebra R B] [Algebra C D] (ι : B →+* D)
    (h : IsPushout (CommRingCat.ofHom (algebraMap R C)) (CommRingCat.ofHom (algebraMap R B))
      (CommRingCat.ofHom (algebraMap C D)) (CommRingCat.ofHom ι)) :
    ∃ e : C ⊗[R] B ≃ₐ[C] D, ∀ x y, e (x ⊗ₜ y) = algebraMap C D x * ι y := by
  algebraize [ι, (algebraMap C D).comp (algebraMap R C)]
  have : IsScalarTower R B D := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have : Algebra.IsPushout R C B D := CommRingCat.isPushout_iff_isPushout.1 h
  exact ⟨Algebra.IsPushout.equiv R C B D, fun x y => Algebra.IsPushout.equiv_tmul R C B D x y⟩
end GlobalTheory.TorsorColim
