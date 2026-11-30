-- Prove2me | Definitions.hex_1d.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqTopOfEtale
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqTopOfEtale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:08:18.13942+00:00
-- url     : https://prove2.me/theorems/1d23a4c5-8cc7-503c-8fc8-71bba801f378
-- title:
--   Bt Order Eq Top Of Etale
-- statement:
--   Definitions and structural lemmas for Bt Order Eq Top Of Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderEqTopOfEtale.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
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
namespace GlobalTheory.CompanionTheory.Ar.BT.EtaleTop
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
end GlobalTheory.CompanionTheory.Ar.BT.EtaleTop


