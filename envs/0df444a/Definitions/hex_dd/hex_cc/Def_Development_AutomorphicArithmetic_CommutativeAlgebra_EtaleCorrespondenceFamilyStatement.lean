-- Prove2me | Definitions.hex_dd.hex_cc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCorrespondenceFamilyStatement
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCorrespondenceFamilyStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:52:06.946693+00:00
-- url     : https://prove2.me/theorems/ddcc4e39-e0ae-5277-9310-ccae3cfbd7e6
-- title:
--   Etale Correspondence Family Statement
-- statement:
--   Definitions and structural lemmas for Etale Correspondence Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCorrespondenceFamilyStatement.lean

import Mathlib
import Definitions.hex_91.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EFam
import Definitions.hex_50.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsSeparatedOfProj
import Definitions.hex_2f.hex_12.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsIntegralRBIff
import Definitions.hex_7f.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsComparisonFamilyNatural
import Definitions.hex_2c.hex_ea.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCorrespondenceFunctionFieldStatementOne
import Definitions.hex_2a.hex_08.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCorrespondenceFunctionFieldStatementTwo
import Definitions.hex_2d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechIsCxOfMono
import Definitions.hex_0e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosureProperties
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
import Definitions.hex_32.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteEtaleFunctionFieldIntegralClosureDifferentStatement
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential GlobalTheory.W1 GlobalTheory.WH
set_option autoImplicit false
section Alg
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
def tr (ι : Type) {κ : Type} (j : κ) : ι ⊕ₗ κ := toLex (Sum.inr j)
def tl {ι : Type} (κ : Type) (i : ι) : ι ⊕ₗ κ := toLex (Sum.inl i)
variable {E E' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
end Alg


