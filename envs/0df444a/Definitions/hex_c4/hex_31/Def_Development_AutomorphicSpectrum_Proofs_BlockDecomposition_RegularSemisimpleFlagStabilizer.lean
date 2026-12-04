-- Prove2me | Definitions.hex_c4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:45.034889+00:00
-- url     : https://prove2.me/theorems/c4319085-0c02-504c-b436-91f0d02a696d
-- title:
--   Regular Semisimple Flag Stabilizer
-- statement:
--   Definitions and structural lemmas for Regular Semisimple Flag Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_06.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduci
import Definitions.hex_7f.hex_2c.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_RestrictRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.LeviConj
open Polynomial
section Idem
variable {E : Type} [Field E] {n : ℕ}
end Idem
section Unip
variable {E : Type} [Field E] (s : E →+* E) {n : ℕ}
end Unip
section Flags
variable {E : Type} [Field E] (s : E →+* E) {n r : ℕ}
abbrev Pj (X : Matrix (Fin n) (Fin r) E) (j : Fin r) : Matrix (Fin n) {l : Fin r // l ≤ j} E :=
  X.submatrix id Subtype.val
def Stab (A : Matrix (Fin n) (Fin n) E) (X : Matrix (Fin n) (Fin r) E) (j : Fin r) : Prop :=
  ∃ C : Matrix {l : Fin r // l ≤ j} {l : Fin r // l ≤ j} E, A * Pj X j = Pj X j * C
end Flags
end GlobalTheory.CompanionTheory.LeviConj


