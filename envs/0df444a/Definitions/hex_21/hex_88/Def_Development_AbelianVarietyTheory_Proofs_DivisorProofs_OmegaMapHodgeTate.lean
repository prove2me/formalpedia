-- Prove2me | Definitions.hex_21.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapHodgeTate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapHodgeTate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:22:48.222151+00:00
-- url     : https://prove2.me/theorems/21880bf5-b947-523d-8a0b-3ee0ebd65fa7
-- title:
--   Omega Map Hodge Tate
-- statement:
--   Definitions and structural lemmas for Omega Map Hodge Tate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapHodgeTate.lean

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_b0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximation
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog hodgeTate)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate bcChar)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
namespace GlobalTheory.ChainPts.SysB.KerRho
section Group
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {GG : PDivGroup p A}
end Group
end GlobalTheory.ChainPts.SysB.KerRho
end


