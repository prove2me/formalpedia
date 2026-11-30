-- Prove2me | Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperators
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperators
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:44.3592+00:00
-- url     : https://prove2.me/theorems/031e6f9d-a66a-547a-9dc0-bdf5c0b15093
-- title:
--   Atkin Lehner Intertwines Hecke Operators
-- statement:
--   Definitions and structural lemmas for Atkin Lehner Intertwines Hecke Operators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerIntertwinesHeckeOperators.lean

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_bb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionHeckeUEqSumSlash
import Definitions.hex_2d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeTOperatorQExpansionSlashSum
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterSlashSumIndepReps
import Definitions.hex_7f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepTOperator
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
namespace GlobalTheory.EisM.AtkinLehner
def alQ (N l : ℕ) (a b c d : ℤ) : M2 := !![(N : ℤ) * a, b; N * l * c, N * d]
def alConj (N l : ℕ) (a b c d : ℤ) (M : M2) : M2 :=
  !![N*a*d*M 0 0 - N*l*a*b*(M 1 0 / ((N : ℤ) * l)) + N*l*c*d*M 0 1 - l*b*c*M 1 1,
     b*d*M 0 0 - l*b^2*(M 1 0 / ((N : ℤ) * l)) + N*d^2*M 0 1 - b*d*M 1 1;
     N*l*(-a*c*M 0 0 + N*a^2*(M 1 0 / ((N : ℤ) * l)) - l*c^2*M 0 1 + a*c*M 1 1),
     -l*b*c*M 0 0 + N*l*a*b*(M 1 0 / ((N : ℤ) * l)) - N*l*c*d*M 0 1 + N*a*d*M 1 1]
def alConjInv (N l : ℕ) (a b c d : ℤ) (M : M2) : M2 :=
  !![N*a*d*M 0 0 + N*l*b*d*(M 1 0 / ((N : ℤ) * l)) - N*l*a*c*M 0 1 - l*b*c*M 1 1,
     -a*b*M 0 0 - l*b^2*(M 1 0 / ((N : ℤ) * l)) + N*a^2*M 0 1 + a*b*M 1 1;
     N*l*(c*d*M 0 0 + N*d^2*(M 1 0 / ((N : ℤ) * l)) - l*c^2*M 0 1 - c*d*M 1 1),
     -l*b*c*M 0 0 - N*l*b*d*(M 1 0 / ((N : ℤ) * l)) + N*l*a*c*M 0 1 + N*a*d*M 1 1]
section
variable {N l : ℕ} {a b c d : ℤ}
end
section
variable {N l : ℕ} {a b c d : ℤ}
end
def toG0 (L : ℕ) (M : M2) (h1 : M.det = 1) (h2 : (L : ℤ) ∣ M 1 0) : Gamma0 L :=
  ⟨⟨M, h1⟩, Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h2)⟩
section
variable {N l : ℕ} {a b c d : ℤ}
end
end GlobalTheory.EisM.AtkinLehner


