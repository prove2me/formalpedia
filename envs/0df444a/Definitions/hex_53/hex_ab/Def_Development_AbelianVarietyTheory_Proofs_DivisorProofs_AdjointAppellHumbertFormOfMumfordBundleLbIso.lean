-- Prove2me | Definitions.hex_53.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAppellHumbertFormOfMumfordBundleLbIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAppellHumbertFormOfMumfordBundleLbIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:01:13.696818+00:00
-- url     : https://prove2.me/theorems/53ab24e1-b2e6-5625-8344-81d5a5ee7155
-- title:
--   Adjoint Appell Humbert Form Of Mumford Bundle Lb Iso
-- statement:
--   Definitions and structural lemmas for Adjoint Appell Humbert Form Of Mumford Bundle Lb Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointAppellHumbertFormOfMumfordBundleLbIso.lean

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingEqExpRiemannFormAppellHumbertFrame
import Definitions.hex_d8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommGroupSixTermRelationToZpowForm
import Definitions.hex_67.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingRiemannForm
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_b9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjoint
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
namespace GlobalTheory.AdjFwd
end GlobalTheory.AdjFwd


