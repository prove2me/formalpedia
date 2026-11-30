-- Prove2me | Definitions.hex_6e.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DiracW
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DiracW
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:57:48.898858+00:00
-- url     : https://prove2.me/theorems/6ee636d1-7e18-555f-aa38-f15886f2d01d
-- title:
--   Dirac W
-- statement:
--   Definitions and structural lemmas for Dirac W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/DiracW.lean

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_20.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DiracCh
import Definitions.hex_d2.hex_54.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_Conclusion2
import Definitions.hex_fc.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_MSymm
import Definitions.hex_d4.hex_96.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_IrrCh
import Definitions.hex_90.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DominantRearrangementProperties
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


