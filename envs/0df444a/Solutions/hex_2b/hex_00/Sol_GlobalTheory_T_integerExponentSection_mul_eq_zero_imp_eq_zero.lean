-- Prove2me | solution 1 for GlobalTheory.T.integerExponentSection_mul_eq_zero_imp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T20:58:42.899976+00:00
-- url     : https://prove2.me/submissions/a282909f-24c2-4acf-9619-cfbf38d15034

import Mathlib
import Definitions.hex_1f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionMulEqZeroImpEqZero
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_1d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionMulEqZeroImpEqZeroStatement
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_0c.hex_ef.Thm_GlobalTheory_SecRingNonZeroDiv_eq_zero_of_mul_eq_zero
import Theorems.hex_6a.hex_f5.Thm_GlobalTheory_ThetaRational_eq_zero_of_mul_eq_zero
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (e : Ix Dw → ℤ) (F : Rul Xo c), F ∈ secZ Xo c e → (∀ Z : Comp Xo c, ∃ y : FrPt Xo c ℂ, LiesOn Z y ∧ evR Xo c F y ≠ 0) → ∀ f ∈ secRing Xo c, F * f = 0 → f = 0 := by
  first | exact @GlobalTheory.SecRingNonZeroDiv.eq_zero_of_mul_eq_zero | exact GlobalTheory.SecRingNonZeroDiv.eq_zero_of_mul_eq_zero | (intros; apply GlobalTheory.SecRingNonZeroDiv.eq_zero_of_mul_eq_zero <;> assumption)
end _root_.GlobalTheory.T
