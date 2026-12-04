-- Prove2me | Definitions.hex_42.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_LefRho
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_LefRho
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T07:55:36.170504+00:00
-- url     : https://prove2.me/theorems/427867b2-40b2-54bc-a619-57ce03a5c20d
-- title:
--   Lef Rho
-- statement:
--   Definitions and structural lemmas for Lef Rho, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/LefRho.lean

import Definitions.hex_bd.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_Fr0Laws
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a9.hex_02.Thm_PositivityTheory_RgBcC_frCont
import Theorems.hex_d5.hex_05.Thm_PositivityTheory_RgBcC_frIso
import Theorems.hex_5b.hex_85.Thm_PositivityTheory_RgBcC_frMulK
import Theorems.hex_39.hex_85.Thm_PositivityTheory_RgBcC_frOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.RgBcC
def lefRho (n : ℕ) (lam : Fin n → ℤ) : Matrix.unitaryGroup (Fin n) ℂ →* (EV n lam →L[ℂ] EV n lam) where
  toFun k := lefFr n lam k.1
  map_one' := frOne n lam
  map_mul' k k' := frMulK n lam k k'
def lefE (n : ℕ) (lam : Fin n → ℤ) : KMod n where
  V := EV n lam
  ρ := lefRho n lam
  iso := frIso n lam
  cont := frCont n lam
end PositivityTheory.RgBcC


