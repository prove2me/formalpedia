-- Prove2me | Definitions.hex_c4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstSumCMul
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstSumCMul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:37:30.591941+00:00
-- url     : https://prove2.me/theorems/c4adb298-56d2-4896-b731-3f78e592853e
-- title:
--   Subst Sum CMul
-- statement:
--   Definitions and structural lemmas for Subst Sum CMul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubstSumCMul.lean

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_a7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetZ
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU GlobalTheory.OnePlace Classical
noncomputable section
namespace GlobalTheory.OnePlace.Ident
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OnePlace.Ident
namespace GlobalTheory.OnePlace.Ident
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OnePlace.Ident
namespace GlobalTheory.OnePlace.Ident
open MvPowerSeries
end GlobalTheory.OnePlace.Ident


