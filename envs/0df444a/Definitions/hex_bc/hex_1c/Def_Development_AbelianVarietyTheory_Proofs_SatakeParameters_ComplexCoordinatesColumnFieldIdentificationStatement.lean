-- Prove2me | Definitions.hex_bc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexCoordinatesColumnFieldIdentificationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexCoordinatesColumnFieldIdentificationStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T16:27:08.537186+00:00
-- url     : https://prove2.me/theorems/bc1cfb2b-adda-5f2c-85e3-4084bda699d6
-- title:
--   Complex Coordinates Column Field Identification Statement
-- statement:
--   Definitions and structural lemmas for Complex Coordinates Column Field Identification Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexCoordinatesColumnFieldIdentificationStatement.lean

import Mathlib
import Definitions.hex_d1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexCoordinatesColumnFieldIdentification
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar


