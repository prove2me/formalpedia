-- Prove2me | Definitions.hex_d1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexCoordinatesColumnFieldIdentification
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexCoordinatesColumnFieldIdentification
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T14:38:12.242596+00:00
-- url     : https://prove2.me/theorems/d17c5d6e-3a54-5615-b543-ab460ee99903
-- title:
--   Complex Coordinates Column Field Identification
-- statement:
--   Definitions and structural lemmas for Complex Coordinates Column Field Identification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexCoordinatesColumnFieldIdentification.lean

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
noncomputable section
namespace GlobalTheory.TwU.SeamEmb
open Formalism.L2.Ker
variable {D : D7} {X : Fields} (s : Seam D X)
end GlobalTheory.TwU.SeamEmb
namespace GlobalTheory.TwU.SeamEmb
open Formalism.L2.Ker
end GlobalTheory.TwU.SeamEmb


