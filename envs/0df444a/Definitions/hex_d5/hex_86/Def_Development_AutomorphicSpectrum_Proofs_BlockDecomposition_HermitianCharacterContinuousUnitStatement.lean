-- Prove2me | Definitions.hex_d5.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterContinuousUnitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterContinuousUnitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:26.22728+00:00
-- url     : https://prove2.me/theorems/d58670a7-9d18-5d7d-b370-32da6d567adb
-- title:
--   Hermitian Character Continuous Unit Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Character Continuous Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCharacterContinuousUnitStatement.lean

import Mathlib
import Definitions.hex_bc.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterContinuousUnit
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_74.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatSectionParabolicChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar


