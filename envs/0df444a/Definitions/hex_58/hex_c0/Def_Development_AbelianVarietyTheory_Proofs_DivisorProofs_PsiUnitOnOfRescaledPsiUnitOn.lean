-- Prove2me | Definitions.hex_58.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnOfRescaledPsiUnitOn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnOfRescaledPsiUnitOn
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:01:06.457326+00:00
-- url     : https://prove2.me/theorems/58c0fa94-a8bf-523a-b9e3-93877fd03d4e
-- title:
--   Psi Unit On Of Rescaled Psi Unit On
-- statement:
--   Definitions and structural lemmas for Psi Unit On Of Rescaled Psi Unit On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiUnitOnOfRescaledPsiUnitOn.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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
namespace GlobalTheory.PolDeg
end GlobalTheory.PolDeg


