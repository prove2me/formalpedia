-- Prove2me | solution 1 for GlobalTheory.KeyFamOfExact.keyFam_of_keyFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:41.291005+00:00
-- url     : https://prove2.me/submissions/59f08b03-aa96-47b3-a29a-9491afce6ff8

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorialStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamUnit
import Definitions.hex_84.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamHomogOfHomog
import Definitions.hex_50.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOfKeyFormula
import Theorems.hex_70.hex_d3.Thm_GlobalTheory_KeyCl_keyFormula_iff
import Theorems.hex_66.hex_cc.Thm_GlobalTheory_KeyFamHomog_famHomog_of_homog
import Theorems.hex_18.hex_8b.Thm_GlobalTheory_KeyFamUnit_famUnit
import Theorems.hex_e1.hex_30.Thm_GlobalTheory_T_thetaKeyRule_valuationUnit_of_functorial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
open GlobalTheory GlobalTheory.KeyFamOfExact
namespace GlobalTheory.KeyFamOfExact
theorem _root_.solution : KeyFormula → KeyFam fun _ => 1 := fun h => by
  obtain ⟨κ, h1, h2, h3, h4, h5⟩ := keyFormula_iff.1 h
  exact ⟨κ, h1, h2, h3, h4, h5, GlobalTheory.KeyFamUnit.famUnit κ h2 h3,
    GlobalTheory.KeyFamHomog.famHomog_of_homog _ κ h1, GlobalTheory.T.thetaKeyRule_valuationUnit_of_functorial κ h2 h3⟩
end GlobalTheory.KeyFamOfExact
