-- Prove2me | Definitions.hex_5a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalEquivariance
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalEquivariance
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T04:58:41.495652+00:00
-- url     : https://prove2.me/theorems/5ae10fce-65c1-5f03-b749-3dcf97129d18
-- title:
--   Matched Triple Local Equivariance
-- statement:
--   Definitions and structural lemmas for Matched Triple Local Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleLocalEquivariance.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaFinitePlacesStatement
import Definitions.hex_cf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrabilityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThKAdj
open scoped ComplexConjugate
open MeasureTheory
section Abstract
variable {V Y : Type*} [AddCommGroup V] [Module ℂ V]
end Abstract
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
end GlobalTheory.ThKAdj
end


