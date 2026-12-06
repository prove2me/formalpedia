-- Prove2me | Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:48:00.706487+00:00
-- url     : https://prove2.me/theorems/28f78235-9430-5541-ab86-f39341e98f72
-- title:
--   Norm Pair Real Points Smul Adelic Vacuum Det Pow
-- statement:
--   Definitions and structural lemmas for Norm Pair Real Points Smul Adelic Vacuum Det Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormPairRealPointsSmulAdelicVacuumDetPow.lean

import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped Classical ComplexOrder
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.NormDict
end GlobalTheory.NormDict


