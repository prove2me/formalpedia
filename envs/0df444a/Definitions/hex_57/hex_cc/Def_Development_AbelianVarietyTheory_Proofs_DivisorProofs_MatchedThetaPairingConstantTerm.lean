-- Prove2me | Definitions.hex_57.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaPairingConstantTerm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaPairingConstantTerm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:46:21.215641+00:00
-- url     : https://prove2.me/theorems/57cccf09-8fcd-539c-88a5-75b63eaa42bd
-- title:
--   Matched Theta Pairing Constant Term
-- statement:
--   Definitions and structural lemmas for Matched Theta Pairing Constant Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaPairingConstantTerm.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicPairEisensteinExistsStatement
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormYXNeZero
import Definitions.hex_8a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtConvZero
import Definitions.hex_e4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnNormMulQhtPow
import Definitions.hex_b5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHeightBoundedStatement
import Definitions.hex_73.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinUnfoldingRapidDecayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThKDblCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThKDblCore


