-- Prove2me | Definitions.hex_d5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTransferThroughTensorIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTransferThroughTensorIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:29:27.915814+00:00
-- url     : https://prove2.me/theorems/d5f2a6b4-7440-52ea-81f5-220e2edff885
-- title:
--   Exists Generator Transfer Through Tensor Iso Statement
-- statement:
--   Definitions and structural lemmas for Exists Generator Transfer Through Tensor Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorTransferThroughTensorIsoStatement.lean

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTransferThroughTensorIso
import Mathlib
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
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


