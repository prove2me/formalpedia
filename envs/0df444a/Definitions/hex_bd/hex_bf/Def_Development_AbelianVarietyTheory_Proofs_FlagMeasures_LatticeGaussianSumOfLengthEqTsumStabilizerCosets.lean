-- Prove2me | Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:28:13.479159+00:00
-- url     : https://prove2.me/theorems/bdbf0741-aec5-5580-a5c5-52e0dbb93730
-- title:
--   Lattice Gaussian Sum Of Length Eq Tsum Stabilizer Cosets
-- statement:
--   Definitions and structural lemmas for Lattice Gaussian Sum Of Length Eq Tsum Stabilizer Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeGaussianSumOfLengthEqTsumStabilizerCosets.lean

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_6c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
variable {I}
end GlobalTheory.StabCosets


