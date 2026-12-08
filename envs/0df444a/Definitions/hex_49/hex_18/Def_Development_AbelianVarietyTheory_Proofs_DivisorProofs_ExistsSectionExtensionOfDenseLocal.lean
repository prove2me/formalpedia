-- Prove2me | Definitions.hex_49.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionExtensionOfDenseLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionExtensionOfDenseLocal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T17:22:59.874939+00:00
-- url     : https://prove2.me/theorems/49184336-543e-58e0-8cea-5763ffbd26cc
-- title:
--   Exists Section Extension Of Dense Local
-- statement:
--   Definitions and structural lemmas for Exists Section Extension Of Dense Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionExtensionOfDenseLocal.lean

import Mathlib
import Definitions.hex_5b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Filter Topology NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.ShFam.BdArc (IsHolPts)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompHS
end GlobalTheory.CompHS


