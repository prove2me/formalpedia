-- Prove2me | Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:06:21.068192+00:00
-- url     : https://prove2.me/theorems/9e837e65-339c-5ffb-b4cc-f547e27aa2db
-- title:
--   Eq Zero Of Tate Twist Invariant Finite Extension
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Tate Twist Invariant Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfTateTwistInvariantFiniteExtension.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AxSenTateComplexPadicFixedClosure
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.MemLoc.TateTwist
variable {l : ℕ} [Fact l.Prime]
abbrev Fz (z : Om l) : IntermediateField ℚ_[l] (Om l) := IntermediateField.adjoin ℚ_[l] {z}
def Vz (z : Om l) (N : ℕ) : Submodule (Fz (z ^ N)) (Om l) :=
  Submodule.span _ {w | ∃ k, ¬ N ∣ k ∧ w = z ^ k}
end GlobalTheory.MemLoc.TateTwist
namespace GlobalTheory.MemLoc
end GlobalTheory.MemLoc


