-- Prove2me | Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:43.040046+00:00
-- url     : https://prove2.me/theorems/15ac56ae-0e8a-5a53-9dcc-690983070ddc
-- title:
--   Parabolic Line Scalar Character
-- statement:
--   Definitions and structural lemmas for Parabolic Line Scalar Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def hypH : Matrix (Fin 2) (Fin 2) E := !![0, 1; 1, 0]
variable {d d₁ : ℕ}
end GlobalTheory.LineStabLevi
namespace GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}
def frQ (hd : d = d₁ + 2) (H : Plane E d d₁) (P : Matrix (Fin d) (Fin d) (AE F E)) :
    Matrix (Fin d₁ ⊕ Fin 2) (Fin d₁ ⊕ Fin 2) (AE F E) :=
  incM F (coframe hd H) * P * incM F (frame H)
end GlobalTheory.LineStabLevi
namespace GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}
end GlobalTheory.LineStabLevi
namespace GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}
end GlobalTheory.LineStabLevi


