-- Prove2me | Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T17:51:59.089492+00:00
-- url     : https://prove2.me/theorems/5f7e08f2-acb7-5fc1-ae1a-88ba6e2452ed
-- title:
--   Cay Mul Conj Transpose
-- statement:
--   Definitions and structural lemmas for Cay Mul Conj Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/CayMulConjTranspose.lean

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
namespace PI.UnitaryGroupMassFormula.HwConjInf
section cx
variable {n : ℕ}
def cay {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := (1 - X) * (1 + X)⁻¹
end cx
section pts
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
def cpt (Y : InfinitePlace L → Matrix (Fin n) (Fin n) ℂ) : (L →+* ℂ) × Fin n × Fin n → ℂ := fun p =>
  if p.1 = (InfinitePlace.mk p.1).embedding then Y (InfinitePlace.mk p.1) p.2.1 p.2.2
  else star (Y (InfinitePlace.mk p.1) p.2.1 p.2.2)
def skewOf (z : Fin n → Fin n → InfinitePlace L → ℂ) (w : InfinitePlace L) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j => z i j w) - (Matrix.of (fun i j => z i j w))ᴴ
end pts
end PI.UnitaryGroupMassFormula.HwConjInf


