-- Prove2me | Definitions.hex_29.hex_db.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_LefData
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_LefData
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:37:41.370346+00:00
-- url     : https://prove2.me/theorems/29dbc8d6-e696-523c-9dad-356858cbda2a
-- title:
--   Lef Data
-- statement:
--   Definitions and structural lemmas for Lef Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/LefData.lean

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_d3.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DualEx
import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SkewHermitianOfUnitaryExp
import Definitions.hex_df.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_EntriesZero
import Definitions.hex_9a.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_TrOnBot
import Definitions.hex_90.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_EvTSum
import Definitions.hex_ff.hex_95.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_WeylEv
import Definitions.hex_1d.hex_22.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_LefForm
import Definitions.hex_37.hex_04.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_RhoStrict
import Definitions.hex_c4.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_MultTrOnBot
import Definitions.hex_63.hex_49.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_WspOrth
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


