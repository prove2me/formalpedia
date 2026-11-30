-- Prove2me | Definitions.hex_d7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_Sl2Core
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_Sl2Core
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:15:34.248242+00:00
-- url     : https://prove2.me/theorems/d72dbd40-bbc4-59bb-ac02-18b8ca0cebed
-- title:
--   Sl2 Core
-- statement:
--   Definitions and structural lemmas for Sl2 Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/Sl2Core.lean

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)


