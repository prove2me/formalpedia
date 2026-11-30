-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_complexFibreIdeal_eq_map_5d0f6ada62a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:40:14.917285+00:00
-- url     : https://prove2.me/submissions/4a2d5994-4fdb-482c-8c9c-6e0023cb8b55

import Mathlib
import Definitions.hex_5c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ComplexFibreIdealBot
import Definitions.hex_de.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Characterised
import Definitions.hex_53.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsIncIdealNeBotDim
import Definitions.hex_fb.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PSpecFirstMemIncIdeal
import Definitions.hex_bb.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_AevalGenericIdealIff
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open GroundTheory.Heights₂.Heights.ComplexFibreCycle
namespace GroundTheory.Heights₂.Heights.ComplexFibreCycle
theorem _root_.solution {n : ℕ} (P : Ideal (MRing (PBlk n))) :
    complexFibreIdeal P = (ObjectsChow.genericIdeal P).map (MvPolynomial.map (Rat.castHom ℂ)) := by
  have h : (MvPolynomial.map (Rat.castHom ℂ)).comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (MvPolynomial.map (Int.castRingHom ℂ) : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℂ) :=
    RingHom.ext fun p => by
      rw [RingHom.comp_apply, MvPolynomial.map_map,
        RingHom.ext_int ((Rat.castHom ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  rw [complexFibreIdeal, ObjectsChow.genericIdeal, Ideal.map_map, h]
end GroundTheory.Heights₂.Heights.ComplexFibreCycle
