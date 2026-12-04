-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.mul_mul_mem_matrixSchwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:12:06.314485+00:00
-- url     : https://prove2.me/submissions/79f30f2b-5bb6-4802-9e0b-fc8582c0aa13

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_GJGlobal_Twist_comp_twistCoord_mem
import Theorems.hex_5b.hex_d2.Thm_GroundTheory_Automorphic_GJMatrix_mem_matrixSchwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Matrix
  GroundTheory.Global GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Twist
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) (a b : GL (Fin n) 𝔸[K]) :
    (fun x => Φ ((a : Matrix (Fin n) (Fin n) 𝔸[K]) * x * (b : Matrix (Fin n) (Fin n) 𝔸[K]))) ∈
      matrixSchwartzBruhat K n := by
  rw [mem_matrixSchwartzBruhat] at hΦ ⊢
  have h := comp_twistCoord_mem hΦ a b
  convert h using 1
  funext z
  rfl
end GroundTheory.Automorphic.GJGlobal
