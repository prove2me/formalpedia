-- Prove2me | Definitions.hex_fc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingTransportGaloisConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingTransportGaloisConjugate
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:41:01.024486+00:00
-- url     : https://prove2.me/theorems/fc91d5ec-0932-599e-8ef7-890c9de4a6c1
-- title:
--   Unitary Labelling Transport Galois Conjugate
-- statement:
--   Definitions and structural lemmas for Unitary Labelling Transport Galois Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLabellingTransportGaloisConjugate.lean

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLabAlt
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsUnitaryClassicalTraitStatement
import Definitions.hex_32.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupLabellingTransportGaloisConjugate
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFibre
import Definitions.hex_ed.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointOverLabelPowRNEqOne
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjUniversalTripleIdentificationStatement
import Definitions.hex_ed.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRechartingsCommonGeometricFibreStatement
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
noncomputable section
namespace GlobalTheory.UPoinc.UGalTrans
end GlobalTheory.UPoinc.UGalTrans


