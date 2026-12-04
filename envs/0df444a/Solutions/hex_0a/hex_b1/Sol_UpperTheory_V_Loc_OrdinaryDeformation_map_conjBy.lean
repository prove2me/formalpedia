-- Prove2me | solution 1 for UpperTheory.V.Loc.OrdinaryDeformation.map_conjBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:16:11.383506+00:00
-- url     : https://prove2.me/submissions/637754b1-42b8-45c5-b574-966886c33872

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_83.hex_ac.Thm_UpperTheory_Reformulated_B_SignActionTheta_map_conjBy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation
variable {G R S T U : Type} [Group G] [CommRing R] [CommRing S] [CommRing T] [CommRing U] {m : ℕ}
namespace UpperTheory.V.Loc.OrdinaryDeformation
theorem _root_.solution (f : R →+* S) (h : GL (Fin m) R) (r : G →* GG m R) :
    (GG.map f).comp (conjBy h r) = conjBy (Matrix.GeneralLinearGroup.map f h) ((GG.map f).comp r) :=
  _root_.UpperTheory.Reformulated.B.SignActionTheta.map_conjBy f h r
end UpperTheory.V.Loc.OrdinaryDeformation
