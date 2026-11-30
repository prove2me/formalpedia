-- Prove2me | Definitions.hex_d8.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfLe
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:33.101537+00:00
-- url     : https://prove2.me/theorems/d8ae4c8b-358e-5d46-824f-c11e0a746805
-- title:
--   Bt Order Eq Of Le
-- statement:
--   Definitions and structural lemmas for Bt Order Eq Of Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderEqOfLe.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_4e.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularAtTranslateStatement
import Definitions.hex_0c.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslateIntoSmallerOpenStatement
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
end GlobalTheory.CompanionTheory.Ar.BT


