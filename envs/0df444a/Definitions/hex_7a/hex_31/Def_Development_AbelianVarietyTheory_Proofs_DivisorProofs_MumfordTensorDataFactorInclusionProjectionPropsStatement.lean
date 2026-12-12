-- Prove2me | Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataFactorInclusionProjectionPropsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataFactorInclusionProjectionPropsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:36:17.187894+00:00
-- url     : https://prove2.me/theorems/7a31d247-59e4-5d1c-8d63-b4e24e21bd34
-- title:
--   Mumford Tensor Data Factor Inclusion Projection Props Statement
-- statement:
--   Definitions and structural lemmas for Mumford Tensor Data Factor Inclusion Projection Props Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordTensorDataFactorInclusionProjectionPropsStatement.lean

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataFactorInclusionProjectionProps
import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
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


