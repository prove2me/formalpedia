-- Prove2me | Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTangentInjectiveAwayFromEtalePlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTangentInjectiveAwayFromEtalePlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:30:07.485623+00:00
-- url     : https://prove2.me/theorems/0520235b-6fa4-5443-ad1a-32cde7341639
-- title:
--   Harris Taylor Tangent Injective Away From Etale Place
-- statement:
--   Definitions and structural lemmas for Harris Taylor Tangent Injective Away From Etale Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTangentInjectiveAwayFromEtalePlace.lean

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
import Definitions.hex_16.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalModuleActionLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.UPel.HT.EtLev.TanInj
open GlobalTheory.UPel.HT.EtLev.TanKill
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
end GlobalTheory.UPel.HT.EtLev.TanInj
namespace GlobalTheory.UPel.HT.EtLev.TanInj
open GlobalTheory.TanPtMod
end GlobalTheory.UPel.HT.EtLev.TanInj


