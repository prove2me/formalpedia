-- Prove2me | Definitions.hex_eb.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorBtOrder
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorBtOrder
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:30:31.979132+00:00
-- url     : https://prove2.me/theorems/ebb22698-963b-5349-b9a1-7e8c1bd6b150
-- title:
--   Exists Denominator Bt Order
-- statement:
--   Definitions and structural lemmas for Exists Denominator Bt Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsDenominatorBtOrder.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
namespace GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
end GlobalTheory.CompanionTheory.Ar.BT


