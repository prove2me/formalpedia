-- Prove2me | Definitions.hex_de.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoOfSameAppellHumbertForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoOfSameAppellHumbertForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:31:20.14258+00:00
-- url     : https://prove2.me/theorems/dea31182-dbe7-5d36-9e26-4152bd79faa1
-- title:
--   Mumford Bundle Iso Of Same Appell Humbert Form
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Iso Of Same Appell Humbert Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleIsoOfSameAppellHumbertForm.lean

import Mathlib
import Definitions.hex_50.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormsAddOfFactorProduct
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory


