-- Prove2me | solution 1 for Formalism.MainNotions.J.period_conditions_of_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:12:13.782125+00:00
-- url     : https://prove2.me/submissions/3bd7dc3f-10ca-4799-a4d1-cee4fbf77afd

import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_cb.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSm
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSy
import Theorems.hex_7d.hex_37.Thm_Formalism_MainNotions_WeightDegreeSizes_gainLe_of_fills
import Theorems.hex_b5.hex_17.Thm_Formalism_MainNotions_WeightDegreeSizes_l2_bound_of_inputs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
    {lev : LevelData D} {Xe : ErrX D} {ce : ErrC}
    (hP : Formalism.MainNotions.WeightDegreeSizes.PairingAtEveryPlace D Dx T) (hE : ErrDefs D L Xe lev K ce) (hET : Formalism.MainNotions.WeightDegreeSizes.LevelPrimeSizes D L)
    (ht : Ties9 D L X Y c) (hS : c.NuServedDef X Y K) (hNT : NuAtTDef D L) (hN : Formalism.MainNotions.WeightDegreeSizes.NuInM D L)
    (hGI : Formalism.MainNotions.WeightDegreeSizes.ServedHasModel X K) (hF : ∀ w, ParametersFill X K w)
    (hcs : ∀ p : ℕ, p.Prime → IsCs D p → p ∈ L.drop) (hG : Formalism.MainNotions.WeightDegreeSizes.LevelPrimeCoprimeStabiliser D)
    (h1 : Formalism.MainNotions.WeilJacquetShalikaLaw.Conclusion1 D L X Y K c Dx T lev Xe ce 1) (h5 : Formalism.MainNotions.WeightDegreeSizes.ValuationAtLevelPrime D Dx T) {C1 C2 : ℝ}
    (hCL : Formalism.MainNotions.LiftErrorLocal.PropositionCLatticeBound D L Xe C1 C2) (hSg : Formalism.MainNotions.WeightDegreeSizes.SgAtG D L Xe C1) (hlin : Formalism.MainNotions.WeightDegreeSizes.PerColSmul D) :
    Formalism.MainNotions.LocalQuadraticParts.adm2 D L :=
  Formalism.MainNotions.WeightDegreeSizes.l2_bound_of_inputs hP hE hET ht hS hNT hN hGI (Formalism.MainNotions.WeightDegreeSizes.gainLe_of_fills hF hcs) hG h1 h5 hCL hSg hlin
end Formalism.MainNotions.J
