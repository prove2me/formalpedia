-- Prove2me | Definitions.hex_12.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTorsionPreimageUniformisedModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTorsionPreimageUniformisedModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:41:16.983202+00:00
-- url     : https://prove2.me/theorems/128f934f-4589-5f68-81d6-d91096a9dfc7
-- title:
--   Exists Theta Torsion Preimage Uniformised Model
-- statement:
--   Definitions and structural lemmas for Exists Theta Torsion Preimage Uniformised Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaTorsionPreimageUniformisedModel.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelLabelledTorsionPoints
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_7c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MulEqOneOfComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


