-- Prove2me | Definitions.hex_66.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIff
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:40:41.905823+00:00
-- url     : https://prove2.me/theorems/66f1996d-51bc-5ff0-b6e5-7a8508ca0220
-- title:
--   Unitary Torus Unipotent Coset Transport Iff
-- statement:
--   Definitions and structural lemmas for Unitary Torus Unipotent Coset Transport Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryTorusUnipotentCosetTransportIff.lean

import Mathlib
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_eb.hex_33.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd Formalism.UG.P
namespace GlobalTheory.SatInd
section CosetTransport
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
end CosetTransport
end GlobalTheory.SatInd
namespace GlobalTheory.SatInd
section CosetTransport2
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
local notation "⟪" b "⟫" => (((b : GU _ _) : GL (Fin _) K) : Matrix (Fin _) (Fin _) K)
end CosetTransport2
end GlobalTheory.SatInd
namespace GlobalTheory.SatInd
section CosetTransport3
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
end CosetTransport3
end GlobalTheory.SatInd


