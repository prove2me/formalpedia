-- Prove2me | Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:54.881933+00:00
-- url     : https://prove2.me/theorems/d52e4c87-1f0b-523e-ae32-38c35bedb1ae
-- title:
--   Rational Unipotent Coordinate Surjective
-- statement:
--   Definitions and structural lemmas for Rational Unipotent Coordinate Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordinateSurjective.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
section Form
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end Form
end GlobalTheory.ThK.UnipDom.RatPt
namespace GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
section Eich
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def eich (x w v : Fin n → E) : Fin n → E :=
  v + fm σ J v w • x + fm σ J v x • w + (fm σ J w w / 2 * fm σ J v x) • x
variable {σ J}
end Eich
end GlobalTheory.ThK.UnipDom.RatPt
namespace GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
section Mat
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def eichM (x w : Fin n → E) : Matrix (Fin n) (Fin n) E :=
  1 + Matrix.vecMulVec x (J *ᵥ fun i => σ (w i)) + Matrix.vecMulVec w (J *ᵥ fun i => σ (x i)) +
    (fm σ J w w / 2) • Matrix.vecMulVec x (J *ᵥ fun i => σ (x i))
variable {σ J}
end Mat
end GlobalTheory.ThK.UnipDom.RatPt
namespace GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
end GlobalTheory.ThK.UnipDom.RatPt
namespace GlobalTheory.ThK.UnipDom.RatPt
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
end GlobalTheory.ThK.UnipDom.RatPt


