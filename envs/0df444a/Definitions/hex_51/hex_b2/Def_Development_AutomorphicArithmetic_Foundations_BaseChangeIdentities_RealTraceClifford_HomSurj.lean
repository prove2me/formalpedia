-- Prove2me | Definitions.hex_51.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_HomSurj
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_HomSurj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:15:43.507223+00:00
-- url     : https://prove2.me/theorems/51b2e69f-6628-5cf1-a366-e05d8dbf344a
-- title:
--   Hom Surj
-- statement:
--   Definitions and structural lemmas for Hom Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/HomSurj.lean

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_68.hex_60.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_DsInfCharCap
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


