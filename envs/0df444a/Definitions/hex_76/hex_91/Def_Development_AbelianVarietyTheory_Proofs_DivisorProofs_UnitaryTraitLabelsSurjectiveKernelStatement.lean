-- Prove2me | Definitions.hex_76.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:50:05.596592+00:00
-- url     : https://prove2.me/theorems/7691037a-350d-509c-8bd4-e458c90ec771
-- title:
--   Unitary Trait Labels Surjective Kernel Statement
-- statement:
--   Definitions and structural lemmas for Unitary Trait Labels Surjective Kernel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTraitLabelsSurjectiveKernelStatement.lean

import Mathlib
import Definitions.hex_76.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernel
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory


