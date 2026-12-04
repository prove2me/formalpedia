-- Prove2me | Definitions.hex_00.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairingOfInvariantTrilinearFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairingOfInvariantTrilinearFormStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:42:48.235319+00:00
-- url     : https://prove2.me/theorems/008bd653-1a33-5054-a24a-8c51ec6d95f5
-- title:
--   Theta Pairing Of Invariant Trilinear Form Statement
-- statement:
--   Definitions and structural lemmas for Theta Pairing Of Invariant Trilinear Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaPairingOfInvariantTrilinearFormStatement.lean

import Mathlib
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairingOfInvariantTrilinearForm
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] GlobalTheory.NPin.ThetaMod.acg GlobalTheory.NPin.ThetaMod.mod


