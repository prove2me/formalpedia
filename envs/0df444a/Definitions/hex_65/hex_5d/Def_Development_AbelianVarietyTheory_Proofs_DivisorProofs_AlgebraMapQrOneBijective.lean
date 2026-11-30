-- Prove2me | Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:23:31.49146+00:00
-- url     : https://prove2.me/theorems/655dbaa0-d379-561a-8ef5-3792e3cd56af
-- title:
--   Algebra Map Qr One Bijective
-- statement:
--   Definitions and structural lemmas for Algebra Map Qr One Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.TorCls.AtP
namespace GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.TorCls.AtP
namespace GlobalTheory.TorCls.AtP
end GlobalTheory.TorCls.AtP
namespace GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.TorCls.AtP
namespace GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
def phiP (G : HTGroup p) : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ →* Gp G :=
  (MonoidHom.snd _ _).prod (Pi.monoidHom fun w =>
    (Units.map ((G.locW w).toRingHom.toMonoidHom)).comp (MonoidHom.fst _ _))
end GlobalTheory.TorCls.AtP
namespace GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
def conjW (G : HTGroup p) (X : (ℚ_[p] ⊗[ℚ] G.C)ˣ) : Gp G →* Gp G :=
  (MonoidHom.id _).prodMap (Pi.monoidHom fun w =>
    (MulAut.conj (Units.map ((G.locW w).toRingHom.toMonoidHom) X)).toMonoidHom.comp (Pi.evalMonoidHom _ w))
end GlobalTheory.TorCls.AtP


