-- Prove2me | solution 1 for GlobalTheory.DiagLagrMove.gram_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:27:26.166071+00:00
-- url     : https://prove2.me/submissions/d0c6e510-4ff3-4743-bb83-6abee479ac3d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceDarbouxCharacter
import Theorems.hex_2d.hex_48.Thm_GlobalTheory_DiagLagrMove_swap_form
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DiagLagrMove
open Matrix
variable {K : Type} [Field K] {σ : K →+* K} {β : Type} [Fintype β] [DecidableEq β]
namespace GlobalTheory.DiagLagrMove
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {J : Matrix β β K} (hJ : (J.map σ)ᵀ = -J) {ν : Type} [Fintype ν]
    [DecidableEq ν] (Z Z' : Matrix β ν K) (h : Zᵀ * J * Z.map σ = 0) (a : Zᵀ * J * Z'.map σ = 1)
    (b : Z'ᵀ * J * Z'.map σ = 0) :
    (fromCols Z Z')ᵀ * J * (fromCols Z Z').map σ = fromBlocks 0 1 (-1) 0 := by
  have h1 : (1 : Matrix ν ν K).map σ = 1 := Matrix.map_one _ (map_zero σ) (map_one σ)
  have c : Z'ᵀ * J * Z.map σ = -1 := by rw [swap_form hσ hJ Z Z', a, h1, Matrix.transpose_one]
  rw [transpose_fromCols, fromRows_mul, fromCols_map, fromRows_mul_fromCols, h, a, b, c]
end GlobalTheory.DiagLagrMove
