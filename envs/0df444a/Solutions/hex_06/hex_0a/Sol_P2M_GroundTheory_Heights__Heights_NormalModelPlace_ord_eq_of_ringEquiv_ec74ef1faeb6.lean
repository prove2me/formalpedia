-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NormalModelPlace_ord_eq_of_ringEquiv_ec74ef1faeb6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:53:47.908019+00:00
-- url     : https://prove2.me/submissions/afad66a7-a624-4154-970e-8543bcc8bf9a

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
namespace GroundTheory.Heights₂.Heights.NormalModelPlace
theorem _root_.solution {A C : Type*} [CommRing A] [CommRing C] (e : A ≃+* C) (x : A) :
    Ring.ord A x = Ring.ord C (e x) := by
  have hJ : Ideal.span {e x} = (Ideal.span {x}).map e := by
    rw [Ideal.map_span, Set.image_singleton]
  let qe := Ideal.quotientEquiv (Ideal.span {x}) (Ideal.span {e x}) e hJ
  have : RingHomSurjective (e : A →+* C) := ⟨e.surjective⟩
  let f : (A ⧸ Ideal.span {x}) →ₛₗ[(e : A →+* C)] (C ⧸ Ideal.span {e x}) :=
    { toFun := qe
      map_add' := qe.map_add
      map_smul' := fun a b => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        change Ideal.Quotient.mk _ (e (a * b)) = Ideal.Quotient.mk _ (e a * e b)
        rw [map_mul] }
  rw [Ring.ord, Ring.ord, Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f qe.bijective)]
end GroundTheory.Heights₂.Heights.NormalModelPlace
