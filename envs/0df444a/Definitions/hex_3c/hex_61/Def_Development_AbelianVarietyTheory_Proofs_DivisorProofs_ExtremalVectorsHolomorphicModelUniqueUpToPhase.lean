-- Prove2me | Definitions.hex_3c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorsHolomorphicModelUniqueUpToPhase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorsHolomorphicModelUniqueUpToPhase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:49:35.010245+00:00
-- url     : https://prove2.me/theorems/3c61ee1b-8b7e-5336-9f46-fe9262373458
-- title:
--   Extremal Vectors Holomorphic Model Unique Up To Phase
-- statement:
--   Definitions and structural lemmas for Extremal Vectors Holomorphic Model Unique Up To Phase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtremalVectorsHolomorphicModelUniqueUpToPhase.lean

import Mathlib
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolLowOnce
open GlobalTheory.HolDict.HolTo GlobalTheory.HolDict.CoefExt
end GlobalTheory.HolLowOnce


