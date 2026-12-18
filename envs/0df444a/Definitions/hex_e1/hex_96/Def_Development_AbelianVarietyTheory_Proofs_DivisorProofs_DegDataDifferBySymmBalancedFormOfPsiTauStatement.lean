-- Prove2me | Definitions.hex_e1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataDifferBySymmBalancedFormOfPsiTauStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataDifferBySymmBalancedFormOfPsiTauStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:45:30.471817+00:00
-- url     : https://prove2.me/theorems/e196f474-065d-5571-ba63-4741ab550609
-- title:
--   Deg Data Differ By Symm Balanced Form Of Psi Tau Statement
-- statement:
--   Definitions and structural lemmas for Deg Data Differ By Symm Balanced Form Of Psi Tau Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegDataDifferBySymmBalancedFormOfPsiTauStatement.lean

import Mathlib
import Definitions.hex_0b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataDifferBySymmBalancedFormOfPsiTau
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


