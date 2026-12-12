-- Prove2me | Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:09.872554+00:00
-- url     : https://prove2.me/theorems/fd86d614-12df-5a5c-8b71-d990d642d594
-- title:
--   Max Theta Vanishing Global
-- statement:
--   Definitions and structural lemmas for Max Theta Vanishing Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxThetaVanishingGlobal.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ThKSocFin
open GlobalTheory.ThKLocSS
section Abstract
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Abstract
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Classical in

def idemAt (v : Pl F) : AF F := pairA F 0 (singleV F v 1)
variable {d : ℕ} {W : Spc F E d}
end GlobalTheory.ThKSocFin


