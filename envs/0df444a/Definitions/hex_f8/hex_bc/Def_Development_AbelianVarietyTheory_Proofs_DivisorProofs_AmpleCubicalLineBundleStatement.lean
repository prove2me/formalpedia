-- Prove2me | Definitions.hex_f8.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleCubicalLineBundleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleCubicalLineBundleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:56:28.688836+00:00
-- url     : https://prove2.me/theorems/f8bc5b4b-25b0-5741-86ad-c69be1d87cc3
-- title:
--   Ample Cubical Line Bundle Statement
-- statement:
--   Definitions and structural lemmas for Ample Cubical Line Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleCubicalLineBundleStatement.lean

import Mathlib
import Definitions.hex_cb.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleCubicalLineBundle
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory


