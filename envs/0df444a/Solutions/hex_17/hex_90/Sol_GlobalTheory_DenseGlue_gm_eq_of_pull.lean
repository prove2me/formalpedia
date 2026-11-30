-- Prove2me | solution 1 for GlobalTheory.DenseGlue.gm_eq_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:23:50.205177+00:00
-- url     : https://prove2.me/submissions/3e9525b2-760c-434f-bfba-40a217fc9102

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_a0.hex_11.Thm_GlobalTheory_PicGlue_germ_pull_eq_stalkMap
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue
namespace GlobalTheory.DenseGlue
theorem _root_.solution {Q P : Scheme.{0}} (J : Q ⟶ P) [IsOpenImmersion J] (q : Q) {O O' : P.Opens}
    (h : J q ∈ O) (h' : J q ∈ O') {s : Γ(P, O)ˣ} {t : Γ(P, O')ˣ} (hst : gm J q O s = gm J q O' t) :
    gm (𝟙 P) (J q) O s = gm (𝟙 P) (J q) O' t := by
  rw [germ_pull_eq_stalkMap J q O h, germ_pull_eq_stalkMap J q O' h'] at hst
  exact Units.map_injective (f := (J.stalkMap q).hom.toMonoidHom)
    (ConcreteCategory.bijective_of_isIso (J.stalkMap q)).1 hst
end GlobalTheory.DenseGlue
