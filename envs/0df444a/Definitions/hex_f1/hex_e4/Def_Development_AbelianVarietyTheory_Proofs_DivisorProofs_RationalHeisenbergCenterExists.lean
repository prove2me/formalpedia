-- Prove2me | Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:14:35.231154+00:00
-- url     : https://prove2.me/theorems/f1e4d7b3-67af-5ad4-b5a9-45a7b6f01fef
-- title:
--   Rational Heisenberg Center Exists
-- statement:
--   Definitions and structural lemmas for Rational Heisenberg Center Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
namespace GlobalTheory.LiftCentral
section Gen
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
end Gen
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def trv (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x : Fin n → E) (f : E) :
    Matrix (Fin n) (Fin n) E :=
  1 - f • Matrix.vecMulVec x (J *ᵥ fun i => σ (x i))
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {x : Fin n → E}
end GlobalTheory.LiftCentral
namespace GlobalTheory.LiftCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LiftCentral
namespace GlobalTheory.LiftCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LiftCentral
namespace GlobalTheory.LiftCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LiftCentral


