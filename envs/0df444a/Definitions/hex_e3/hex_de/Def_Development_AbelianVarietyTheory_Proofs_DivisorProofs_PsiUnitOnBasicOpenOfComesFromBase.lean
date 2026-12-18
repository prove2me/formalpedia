-- Prove2me | Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnBasicOpenOfComesFromBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnBasicOpenOfComesFromBase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:46:06.746293+00:00
-- url     : https://prove2.me/theorems/e3de7365-0798-5d87-977f-505a184d47fe
-- title:
--   Psi Unit On Basic Open Of Comes From Base
-- statement:
--   Definitions and structural lemmas for Psi Unit On Basic Open Of Comes From Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiUnitOnBasicOpenOfComesFromBase.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnUnivOfPullbackGeneratingStatement
import Definitions.hex_38.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnOfRescaledPsiUnitOnStatement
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UnitOpen
end GlobalTheory.UnitOpen


