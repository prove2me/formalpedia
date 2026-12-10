-- Prove2me | Definitions.hex_70.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatioStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatioStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T16:27:28.798336+00:00
-- url     : https://prove2.me/theorems/709a7a50-f6e3-5b21-80f0-834fb6ab9c39
-- title:
--   Prime Localization Companion Lattice Eq Of Localizatio Statement
-- statement:
--   Definitions and structural lemmas for Prime Localization Companion Lattice Eq Of Localizatio Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatioStatement.lean

import Mathlib
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatio
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open Formalism.UG (bc prV)
open scoped TensorProduct Matrix


