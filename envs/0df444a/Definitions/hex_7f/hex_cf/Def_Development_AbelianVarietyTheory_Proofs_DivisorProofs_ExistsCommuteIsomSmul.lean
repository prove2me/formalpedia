-- Prove2me | Definitions.hex_7f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommuteIsomSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommuteIsomSmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:09:13.244925+00:00
-- url     : https://prove2.me/theorems/7fcf4cd4-9ce0-5c88-ab90-39b82c0ceb08
-- title:
--   Exists Commute Isom Smul
-- statement:
--   Definitions and structural lemmas for Exists Commute Isom Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommuteIsomSmul.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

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
namespace GlobalTheory.CartanLines
variable {n : ℕ}
def sform (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n → ℂ) : ℂ := a ⬝ᵥ M *ᵥ star b
def refl (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (ν : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - ν • Matrix.vecMulVec w (M *ᵥ star w)
section Cartan
variable {M θ : Matrix (Fin n) (Fin n) ℂ}
end Cartan
section Step
variable {M θ : Matrix (Fin n) (Fin n) ℂ}
noncomputable def plusPart (θ : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Fin n → ℂ := (1 / 2 : ℂ) • (v + θ *ᵥ v)
noncomputable def minusPart (θ : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Fin n → ℂ := (1 / 2 : ℂ) • (v - θ *ᵥ v)
end Step
end GlobalTheory.CartanLines


