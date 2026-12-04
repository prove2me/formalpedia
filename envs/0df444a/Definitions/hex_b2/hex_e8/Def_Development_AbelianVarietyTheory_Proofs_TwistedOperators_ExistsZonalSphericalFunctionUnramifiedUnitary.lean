-- Prove2me | Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:42:54.545951+00:00
-- url     : https://prove2.me/theorems/b2e8859d-2f75-5aa6-8d26-da560054ef49
-- title:
--   Exists Zonal Spherical Function Unramified Unitary
-- statement:
--   Definitions and structural lemmas for Exists Zonal Spherical Function Unramified Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsZonalSphericalFunctionUnramifiedUnitary.lean

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG (IsUnramInv GU KU Hecke dosetInd)
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists
open Formalism.UG
section Generic
variable {G : Type} [Group G] {K : Subgroup G}
def cosetsIn (K : Subgroup G) (g : G) : Set (G ⧸ K) := {x | ∃ a b : K, x.out = (a : G) * g * b}
end Generic
end GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists


