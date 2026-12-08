-- Prove2me | Definitions.hex_8b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharacterOnStabilizerEqProdResidueCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharacterOnStabilizerEqProdResidueCharacter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T01:00:44.869708+00:00
-- url     : https://prove2.me/theorems/8b50f4e0-4e77-5b6c-9d00-cb6d609127c4
-- title:
--   Level Character On Stabilizer Eq Prod Residue Character
-- statement:
--   Definitions and structural lemmas for Level Character On Stabilizer Eq Prod Residue Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelCharacterOnStabilizerEqProdResidueCharacter.lean

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiSRfl
import Definitions.hex_20.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDatStatement
import Definitions.hex_ab.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OtherInstanceCharacterEqConjInstancePsiValueInteStatement
import Definitions.hex_96.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjInstanceCharacterEqProdResidueFieldAddCharsStatement
import Definitions.hex_3d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesOverNormAndCoverWithConjugatesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
namespace GlobalTheory.SeeConjChar
end GlobalTheory.SeeConjChar


