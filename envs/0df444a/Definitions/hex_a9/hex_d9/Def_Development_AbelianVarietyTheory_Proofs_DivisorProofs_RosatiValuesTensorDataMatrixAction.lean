-- Prove2me | Definitions.hex_a9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiValuesTensorDataMatrixAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiValuesTensorDataMatrixAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:17:32.510874+00:00
-- url     : https://prove2.me/theorems/a9d99b91-7265-561d-9f87-4401e890c641
-- title:
--   Rosati Values Tensor Data Matrix Action
-- statement:
--   Definitions and structural lemmas for Rosati Values Tensor Data Matrix Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiValuesTensorDataMatrixAction.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_ed.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataValuesFactsStatement
import Definitions.hex_01.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtRelVIff
import Definitions.hex_27.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiValueTensorDataTransportLambdaBundleStatement
import Definitions.hex_82.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorComponentsTorusExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
namespace GlobalTheory.Mum.TensRos
end GlobalTheory.Mum.TensRos


