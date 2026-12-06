-- Prove2me | Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:39:26.854294+00:00
-- url     : https://prove2.me/theorems/b3246be2-e08c-5531-af44-6769d94d14bd
-- title:
--   Unitary Local Torus Factorization
-- statement:
--   Definitions and structural lemmas for Unitary Local Torus Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLocalTorusFactorization.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.PlaneLeviAt
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def dg (σ : E →ₐ[F] E) (t : (AE F E)ˣ) : Matrix (Fin 2) (Fin 2) (AE F E) :=
  Matrix.diagonal ![t.1, cA σ (t⁻¹).1]
def blkT {d₁ : ℕ} (σ : E →ₐ[F] E) (t : (AE F E)ˣ) (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) :
    Matrix (Fin d₁ ⊕ Fin 2) (Fin d₁ ⊕ Fin 2) (AE F E) :=
  Matrix.fromBlocks g 0 0 (dg σ t)
def leviT {d d₁ : ℕ} (σ : E →ₐ[F] E) (hd : d = d₁ + 2) (H' : Plane E d d₁) (t : (AE F E)ˣ)
    (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) : Matrix (Fin d) (Fin d) (AE F E) :=
  incM F (frame H') * blkT σ t g * incM F (coframe hd H')
section
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H' : Plane E d d₁}
end
end GlobalTheory.PlaneLeviAt
namespace GlobalTheory.PlaneLeviAt
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H' : Plane E d d₁}
end GlobalTheory.PlaneLeviAt
namespace GlobalTheory.PlaneLeviAt
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.PlaneLeviAt


