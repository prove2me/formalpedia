-- Prove2me | Definitions.hex_72.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPolFormIsNabla
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPolFormIsNabla
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:39:12.823986+00:00
-- url     : https://prove2.me/theorems/722c6210-f9bc-5ab5-b4f7-33f70dbd8899
-- title:
--   Is Pol Form Is Nabla
-- statement:
--   Definitions and structural lemmas for Is Pol Form Is Nabla, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPolFormIsNabla.lean

import Mathlib
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntLatGEqCanLatOfSurjective
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibility
import Definitions.hex_06.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompOfIsFilLift
import Definitions.hex_27.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDualCrystal
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS GlobalTheory.LogDR GlobalTheory.CanExtM
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PolFormNabla
end GlobalTheory.PolFormNabla


