-- Prove2me | Definitions.hex_5b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetModNeZeroIff
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetModNeZeroIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:31.117776+00:00
-- url     : https://prove2.me/theorems/5bf1dc5d-b3b6-5d98-bf80-b2e76d42aea6
-- title:
--   Det Mod Ne Zero Iff
-- statement:
--   Definitions and structural lemmas for Det Mod Ne Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetModNeZeroIff.lean

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_HeckeFlatSpecialisation
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussBinomMulProd
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IntegralMatrixTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical BigOperators
open IsLocalRing Module Matrix
noncomputable section
namespace GlobalTheory.AdaptedLocalData
open GlobalTheory.IndefiniteRowSideFullHecke.HeckeFlatSpecialisation
section Field
variable {k : Type} [Field k]
end Field
section Local
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {F : Type} [Field F] [Algebra O F] [IsFractionRing O F]
variable [Finite (ResidueField O)]
end Local
end GlobalTheory.AdaptedLocalData


