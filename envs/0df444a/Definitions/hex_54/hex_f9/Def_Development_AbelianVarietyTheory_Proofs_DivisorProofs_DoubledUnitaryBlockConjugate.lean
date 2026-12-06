-- Prove2me | Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:50:30.02822+00:00
-- url     : https://prove2.me/theorems/54f9864f-2595-5857-9d21-8a88108b7788
-- title:
--   Doubled Unitary Block Conjugate
-- statement:
--   Definitions and structural lemmas for Doubled Unitary Block Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryBlockConjugate.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.DblWitt
open Matrix GlobalTheory.PlaneLeviExt
variable {E : Type} [Field E] [NumberField E]
def q₁ : Matrix (Fin 2) (Fin 2) E := !![2⁻¹, 2⁻¹; -2⁻¹, 2⁻¹]
def q₂ : Matrix (Fin 2) (Fin 2) E := !![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹]
def q₃ : Matrix (Fin 2) (Fin 2) E := !![2⁻¹, -2⁻¹; -2⁻¹, -2⁻¹]
def q₄ : Matrix (Fin 2) (Fin 2) E := !![2⁻¹, -2⁻¹; 2⁻¹, 2⁻¹]
def rot (d₁ : ℕ) : Matrix ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) E :=
  fromBlocks (fromBlocks 1 0 0 q₁) (fromBlocks 0 0 0 q₂) (fromBlocks 0 0 0 q₃) (fromBlocks 1 0 0 q₄)
def sd (d₁ : ℕ) : Matrix (Fin 2 ⊕ Fin d₁) (Fin d₁ ⊕ Fin 2) E := fromBlocks 0 !![1, 1; 1, -1] 1 0
def sdInv (d₁ : ℕ) : Matrix (Fin d₁ ⊕ Fin 2) (Fin 2 ⊕ Fin d₁) E := fromBlocks 0 1 !![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹] 0
def lagCoord (d₁ : ℕ) : Matrix ((Fin d₁ ⊕ Fin 2) ⊕ (Fin d₁ ⊕ Fin 2)) (Fin 2 ⊕ Fin d₁) E :=
  fromRows (fromBlocks 0 1 !![1, 0; 0, 0] 0) (fromBlocks 0 1 !![0, 1; 0, 0] 0)
end GlobalTheory.DblWitt
namespace GlobalTheory.DblWitt
open Matrix GlobalTheory.PlaneLeviExt
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.DblWitt
namespace GlobalTheory.DblWitt
open Matrix GlobalTheory.PlaneLeviExt
end GlobalTheory.DblWitt
namespace GlobalTheory.DblWitt
open Matrix GlobalTheory.PlaneLeviExt
end GlobalTheory.DblWitt


