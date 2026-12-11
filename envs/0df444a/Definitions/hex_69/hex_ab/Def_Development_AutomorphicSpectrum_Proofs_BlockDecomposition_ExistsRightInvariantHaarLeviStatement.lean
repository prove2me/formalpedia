-- Prove2me | Definitions.hex_69.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightInvariantHaarLeviStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightInvariantHaarLeviStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T22:04:20.658088+00:00
-- url     : https://prove2.me/theorems/69ab745e-e597-5c6c-94c4-ca7a0c786f0c
-- title:
--   Exists Right Invariant Haar Levi Statement
-- statement:
--   Definitions and structural lemmas for Exists Right Invariant Haar Levi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRightInvariantHaarLeviStatement.lean

import Mathlib
import Definitions.hex_aa.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightInvariantHaarLevi
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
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
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar


