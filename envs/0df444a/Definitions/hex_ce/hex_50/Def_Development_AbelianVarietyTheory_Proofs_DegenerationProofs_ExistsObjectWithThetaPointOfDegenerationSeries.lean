-- Prove2me | Definitions.hex_ce.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeries
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeries
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:45:40.898426+00:00
-- url     : https://prove2.me/theorems/ce50dd75-b64e-5d6a-81ea-8c072245da76
-- title:
--   Exists Object With Theta Point Of Degeneration Series
-- statement:
--   Definitions and structural lemmas for Exists Object With Theta Point Of Degeneration Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsObjectWithThetaPointOfDegenerationSeries.lean

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MemOfIsIntegralElem
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositive
import Definitions.hex_d4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EvalTwistTxEqZeroOfAevalArcTx
import Definitions.hex_8d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSeriesIdentityPrincipleComplexPointsStatement
import Definitions.hex_96.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemThetaPointsOfClosureCosetConditionStatement
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Ex.OneLevel
section Arith
open Polynomial
end Arith
def scaleForm {O : Type} [CommRing O] {N : NumD O} {k : ℕ} (β : N.Form k) (j : ℕ) (hj : 0 < j) : N.Form j where
  be := (j : ℤ) • β.be
  symm y z := congrArg ((j : ℤ) * ·) (β.symm y z)
  pos y hy := mul_pos (Int.natCast_pos.2 hj) (β.pos y hy)
  dvd y z := by
    change _ ∣ (j : ℤ) * β.be y z
    rw [mul_comm 2]
    exact mul_dvd_mul_left _ ((Dvd.intro _ rfl).trans (β.dvd y z))
end GlobalTheory.Ex.OneLevel
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.OneLevel
end GlobalTheory.Ex.OneLevel


