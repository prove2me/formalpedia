-- Prove2me | Definitions.hex_b2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentToComponentCompactification
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentToComponentCompactification
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:39:31.388638+00:00
-- url     : https://prove2.me/theorems/b2e9c800-f968-5940-b6cb-1597dadc5a68
-- title:
--   Ideal Descent To Component Compactification
-- statement:
--   Definitions and structural lemmas for Ideal Descent To Component Compactification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealDescentToComponentCompactification.lean

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_d8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryNormDescentIdealToComponentStatement
import Definitions.hex_88.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLiftsToThetaSetupModelStatement
import Definitions.hex_f6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationFunctionMulRamificationIndexStatement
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
namespace GlobalTheory.UPoincDown
end GlobalTheory.UPoincDown


