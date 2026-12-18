-- Prove2me | Definitions.hex_08.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterValueMemLocalUnitsMulSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterValueMemLocalUnitsMulSubfield
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:37:04.854163+00:00
-- url     : https://prove2.me/theorems/08153732-50d0-51f0-b87e-1d9d12907ce9
-- title:
--   Character Value Mem Local Units Mul Subfield
-- statement:
--   Definitions and structural lemmas for Character Value Mem Local Units Mul Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterValueMemLocalUnitsMulSubfield.lean

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_82.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValMemOfCorrPull
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_74.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseWith
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisGen
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionNe
import Theorems.hex_da.hex_fe.Thm_Formalism_DivisionValues_W5_tele
import Theorems.hex_d6.hex_45.Thm_GlobalTheory_Poinc_Sep_Coef_prod_mem
import Theorems.hex_f3.hex_17.Thm_GlobalTheory_Poinc_Sep_Coef_root_mem
import Theorems.hex_91.hex_88.Thm_GlobalTheory_Poinc_Sep_Coef_tele

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory.Poinc.ThetaOne GlobalTheory.Poinc.Sep GlobalTheory.UT GlobalTheory.FieldBaseChange
noncomputable section
namespace GlobalTheory.USep.EvG
open GlobalTheory.Poinc.Sep.Coef (om tele root_mem prod_mem)
end GlobalTheory.USep.EvG


