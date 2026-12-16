-- Prove2me | Definitions.hex_c6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCellQuotientByRadicalOfMemCone
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCellQuotientByRadicalOfMemCone
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:09.625533+00:00
-- url     : https://prove2.me/theorems/c6ad3dba-cceb-5e09-94d6-1cf20273f0b7
-- title:
--   Exists Cell Quotient By Radical Of Mem Cone
-- statement:
--   Definitions and structural lemmas for Exists Cell Quotient By Radical Of Mem Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCellQuotientByRadicalOfMemCone.lean

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
namespace GlobalTheory.PolFan.CarDim
section Descend
variable {O : Type} [CommRing O] {X : Type} [AddCommGroup X] [Module O X]
end Descend
end GlobalTheory.PolFan.CarDim


