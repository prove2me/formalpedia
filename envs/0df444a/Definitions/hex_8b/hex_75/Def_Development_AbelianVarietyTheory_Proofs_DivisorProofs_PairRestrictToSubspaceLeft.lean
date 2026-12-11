-- Prove2me | Definitions.hex_8b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceLeft
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceLeft
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:17:55.271747+00:00
-- url     : https://prove2.me/theorems/8b75c9bc-36d6-5f68-a79a-ab68cb95e42b
-- title:
--   Pair Restrict To Subspace Left
-- statement:
--   Definitions and structural lemmas for Pair Restrict To Subspace Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceLeft.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_f0.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairRestrictionThetaStatement
import Definitions.hex_fb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSumCompositionStatement
import Definitions.hex_2b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDirectSumExistsStatement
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
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.EvZeroUniqDbl
open scoped Classical
end GlobalTheory.EvZeroUniqDbl


