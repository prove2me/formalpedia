-- Prove2me | Definitions.hex_0a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixProjEqOneOfSuppAtDistinctFinitePlace
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixProjEqOneOfSuppAtDistinctFinitePlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T01:48:19.138631+00:00
-- url     : https://prove2.me/theorems/0abec14d-cba7-5cbb-9354-15693d262565
-- title:
--   Matrix Proj Eq One Of Supp At Distinct Finite Place
-- statement:
--   Definitions and structural lemmas for Matrix Proj Eq One Of Supp At Distinct Finite Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixProjEqOneOfSuppAtDistinctFinitePlace.lean

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentMulEntryEqZeroOfCutInverse
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinPartAlgebraMap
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.OtherPlace
end GlobalTheory.OtherPlace


