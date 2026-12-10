-- Prove2me | Definitions.hex_73.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFixatorOfColumnsIsSemidirectLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFixatorOfColumnsIsSemidirectLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T04:51:00.427193+00:00
-- url     : https://prove2.me/theorems/735da790-483b-57cc-9b41-95c54475bd80
-- title:
--   Rational Fixator Of Columns Is Semidirect Lattice
-- statement:
--   Definitions and structural lemmas for Rational Fixator Of Columns Is Semidirect Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFixatorOfColumnsIsSemidirectLattice.lean

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFixatorEqUnipotentRadicalMulCommonFixatorStatement
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFrameDecompositionSubgroupPropertiesStatement
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
namespace GlobalTheory.SphEis
end GlobalTheory.SphEis


