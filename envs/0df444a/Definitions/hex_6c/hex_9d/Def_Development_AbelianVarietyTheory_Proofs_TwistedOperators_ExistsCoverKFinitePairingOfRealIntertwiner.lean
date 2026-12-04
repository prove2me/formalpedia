-- Prove2me | Definitions.hex_6c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoverKFinitePairingOfRealIntertwiner
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoverKFinitePairingOfRealIntertwiner
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:29:13.505+00:00
-- url     : https://prove2.me/theorems/6c9d3fe8-f557-5bc7-8938-19de6601c8cd
-- title:
--   Exists Cover KFinite Pairing Of Real Intertwiner
-- statement:
--   Definitions and structural lemmas for Exists Cover KFinite Pairing Of Real Intertwiner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCoverKFinitePairingOfRealIntertwiner.lean

import Mathlib
import Definitions.hex_8c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqMulProdOfPartial
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealLine
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.Chain.RealIt.LocalFromCover
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Chain.RealLine.CoverFromLocal
section General
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
def realOf (U : E ≃ₗᵢ⋆[ℂ] F) : E →L[ℝ] F where
  toFun := U
  map_add' := map_add U
  map_smul' r x := by
    rw [← Complex.coe_smul, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
    rfl
  cont := U.continuous
end General
end GlobalTheory.Chain.RealLine.CoverFromLocal
end


