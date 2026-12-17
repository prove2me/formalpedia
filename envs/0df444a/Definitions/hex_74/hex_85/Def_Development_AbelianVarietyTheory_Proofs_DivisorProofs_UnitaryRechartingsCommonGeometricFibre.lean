-- Prove2me | Definitions.hex_74.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRechartingsCommonGeometricFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRechartingsCommonGeometricFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:32:03.271737+00:00
-- url     : https://prove2.me/theorems/74853f24-ce9f-56e0-ae5a-2fb45e916810
-- title:
--   Unitary Rechartings Common Geometric Fibre
-- statement:
--   Definitions and structural lemmas for Unitary Rechartings Common Geometric Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRechartingsCommonGeometricFibre.lean

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFibre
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
namespace GlobalTheory.UPoinc.USpreadU
open GlobalTheory.Poinc.GalTrans GlobalTheory.CechPic
end GlobalTheory.UPoinc.USpreadU


