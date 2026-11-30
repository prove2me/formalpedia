-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.diagonalGL_mem_Gamma0Level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:59:41.606136+00:00
-- url     : https://prove2.me/submissions/cb7be8d5-11d3-450c-947e-4d153f8ac9b2

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_9e.hex_1f.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_01.hex_09.Thm_GroundTheory_Global_IdeleGroup_mem_finiteLevel
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL



set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {a : 𝔸fˣ} (ha : a ∈ finiteLevel 0) :
    diagonalGL (Pi.mulSingle (0 : Fin 2) a) ∈ Gamma0Level N := by
  rw [mem_finiteLevel] at ha
  have hv : ∀ v, (a : 𝔸f) v ∈ v.adicCompletionIntegers ℚ ∧
      ((a⁻¹ : 𝔸fˣ) : 𝔸f) v ∈ v.adicCompletionIntegers ℚ := by
    intro v
    have := ha v
    rw [Pi.zero_apply, unitsLevel_zero, Submonoid.mem_units_iff] at this
    refine ⟨this.1, ?_⟩
    have h := this.2
    rwa [← map_inv] at h
  have key : ∀ b : 𝔸fˣ, (∀ v, (b : 𝔸f) v ∈ v.adicCompletionIntegers ℚ) →
      ∀ i j, ((diagonalGL (Pi.mulSingle (0 : Fin 2) b) : FiniteAdelicGL ℚ 2) :
        Matrix (Fin 2) (Fin 2) 𝔸f) i j ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := by
    intro b hb i j
    rw [coe_diagonalGL, Matrix.diagonal_apply]
    split_ifs with hij
    · rw [Pi.mulSingle_apply]
      split_ifs
      · exact hb
      · exact one_mem _
    · exact zero_mem _
  refine ⟨?_, ?_⟩
  · rw [mem_integralFiniteGL_iff, ← map_inv]
    refine ⟨key a fun v => (hv v).1, ?_⟩
    rw [← Pi.mulSingle_inv]
    exact key a⁻¹ fun v => (hv v).2
  · rw [coe_diagonalGL, Matrix.diagonal_apply_ne _ (by decide)]
    exact zero_mem_levelIdeal N
end GroundTheory.Automorphic.GL2Classical
