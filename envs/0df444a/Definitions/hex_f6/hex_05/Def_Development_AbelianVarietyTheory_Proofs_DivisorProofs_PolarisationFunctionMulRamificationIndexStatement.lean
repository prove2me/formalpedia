-- Prove2me | Definitions.hex_f6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationFunctionMulRamificationIndexStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationFunctionMulRamificationIndexStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:55:15.022472+00:00
-- url     : https://prove2.me/theorems/f605c50f-98c2-5309-86c9-efc779919711
-- title:
--   Polarisation Function Mul Ramification Index Statement
-- statement:
--   Definitions and structural lemmas for Polarisation Function Mul Ramification Index Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisationFunctionMulRamificationIndexStatement.lean

import Mathlib
import Definitions.hex_9e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationFunctionMulRamificationIndex
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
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
open GlobalTheory
open Classical


