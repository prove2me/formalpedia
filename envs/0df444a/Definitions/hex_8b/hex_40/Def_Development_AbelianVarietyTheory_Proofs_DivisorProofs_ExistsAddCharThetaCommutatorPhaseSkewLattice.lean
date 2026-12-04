-- Prove2me | Definitions.hex_8b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAddCharThetaCommutatorPhaseSkewLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAddCharThetaCommutatorPhaseSkewLattice
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:43:00.355632+00:00
-- url     : https://prove2.me/theorems/8b400604-dc9d-5a30-bb08-659696a519d0
-- title:
--   Exists Add Char Theta Commutator Phase Skew Lattice
-- statement:
--   Definitions and structural lemmas for Exists Add Char Theta Commutator Phase Skew Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAddCharThetaCommutatorPhaseSkewLattice.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
namespace GlobalTheory.CommPhase
end GlobalTheory.CommPhase


