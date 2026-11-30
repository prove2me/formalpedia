-- Prove2me | Definitions.hex_e7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCovolumeLatticeStabiliserUnitaryRealPoints
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCovolumeLatticeStabiliserUnitaryRealPoints
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:45.359223+00:00
-- url     : https://prove2.me/theorems/e70de75d-426f-572c-a6a5-27c32f5b47be
-- title:
--   Finite Covolume Lattice Stabiliser Unitary Real Points
-- statement:
--   Definitions and structural lemmas for Finite Covolume Lattice Stabiliser Unitary Real Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteCovolumeLatticeStabiliserUnitaryRealPoints.lean

import Mathlib
import Definitions.hex_5e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundOrthonormalFrame
import Definitions.hex_b5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDataLattice
import Definitions.hex_05.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLeGramEqSgn
import Definitions.hex_86.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralConj
import Definitions.hex_bf.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCovolumeRealPoints
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.MixedSignature
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up MeasureTheory Topology
open scoped ComplexOrder ENNReal Matrix ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
end GlobalTheory.MixedSignature


