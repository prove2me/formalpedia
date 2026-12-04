-- Prove2me | Definitions.hex_60.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometryTransportUniqueModStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometryTransportUniqueModStabilizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T06:53:14.089596+00:00
-- url     : https://prove2.me/theorems/601db6fa-5c47-5ec5-af4a-a8247e209f87
-- title:
--   Adelic Isometry Transport Unique Mod Stabilizer
-- statement:
--   Definitions and structural lemmas for Adelic Isometry Transport Unique Mod Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicIsometryTransportUniqueModStabilizer.lean

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
namespace GlobalTheory.TransportUnique
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {A : Type} [CommRing A]
end Gen
variable {D : D7}
end GlobalTheory.TransportUnique
end


