-- Prove2me | Definitions.hex_c7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBoundMatrixBySymplecticFormHomAtRealPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBoundMatrixBySymplecticFormHomAtRealPlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:53:47.714369+00:00
-- url     : https://prove2.me/theorems/c7e7f628-2025-50e8-bb12-b9e8af81a4d1
-- title:
--   Exists Bound Matrix By Symplectic Form Hom At Real Place
-- statement:
--   Definitions and structural lemmas for Exists Bound Matrix By Symplectic Form Hom At Real Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsBoundMatrixBySymplecticFormHomAtRealPlace.lean

import Mathlib
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_93.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StdCharAnnihilatorOpenSubgroupFinPartCompact
import Definitions.hex_62.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAnnihilatorOpenSubgroupInBox
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumCommutantPreservesLatticeVacua
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SymplBound
end GlobalTheory.SymplBound


