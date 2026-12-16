-- Prove2me | Definitions.hex_e5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAppellHumbertFormOfMumfordBundleLbIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAppellHumbertFormOfMumfordBundleLbIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:28:46.181024+00:00
-- url     : https://prove2.me/theorems/e5e5db3d-701d-5cf1-a49d-b43e64f547ce
-- title:
--   Adjoint Appell Humbert Form Of Mumford Bundle Lb Iso Statement
-- statement:
--   Definitions and structural lemmas for Adjoint Appell Humbert Form Of Mumford Bundle Lb Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointAppellHumbertFormOfMumfordBundleLbIsoStatement.lean

import Mathlib
import Definitions.hex_53.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAppellHumbertFormOfMumfordBundleLbIso
import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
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


