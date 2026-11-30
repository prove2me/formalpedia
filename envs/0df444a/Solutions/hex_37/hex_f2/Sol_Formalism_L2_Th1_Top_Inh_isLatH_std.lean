-- Prove2me | solution 1 for Formalism.L2.Th1.Top.Inh.isLatH_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:05:43.692466+00:00
-- url     : https://prove2.me/submissions/e121bcfa-d699-40c9-a583-62970ff9b404

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
import Theorems.hex_4e.hex_8f.Thm_Formalism_L2_Th1_Top_Inh_block_diag_smul_one
import Theorems.hex_d6.hex_de.Thm_Formalism_L2_Th1_Top_Inh_fourth_power_standard_lattice
import Theorems.hex_09.hex_0b.Thm_Formalism_L2_Th1_Top_Inh_imgLat_refl
import Theorems.hex_fd.hex_cd.Thm_Formalism_L2_Th1_Top_Inh_relIdx_self
import Theorems.hex_f4.hex_01.Thm_Formalism_L2_Th1_Top_Inh_cmTheta_mul_mem
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat
import Theorems.hex_d9.hex_24.Thm_Formalism_L2_Th1_H_stdSelfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.Inh
open Formalism.L2.Th1.D
open Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual)
namespace Formalism.L2.Th1.Top.Inh
theorem _root_.solution (a₀ : ℕ) (b₀ c₀ : ℤ) (dK : ℕ) (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ) (hlam : lam ≠ 0)
    (hok : CmOK a₀ b₀ c₀ dK) (n : Type) [Fintype n] [DecidableEq n] :
    ∃ (h : Matrix n n ℂ) (Λ : AddSubgroup (n → ℂ)) (g₀ : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ)),
      IsLatH (cmL a₀ b₀ dK ha hdK lam hlam) b₀ dK h Λ g₀ := by
  set L := cmL a₀ b₀ dK ha hdK lam hlam with hL
  refine ⟨((Formalism.L2.Th1.F.area L : ℝ) : ℂ)⁻¹ • (1 : Matrix n n ℂ), stdLat L n,
    LinearEquiv.refl ℂ (Fin 4 × n → ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [block_diag_smul_one]
    rfl
  · exact Formalism.L2.Th1.H.stdSelfDual L n
  · intro x hx
    rw [Formalism.L2.Th1.H.mem_stdLat] at hx ⊢
    intro i
    exact cmTheta_mul_mem a₀ b₀ c₀ dK ha hdK lam hlam hok (x i) (hx i)
  · rw [imgLat_refl, fourth_power_standard_lattice, relIdx_self]; exact one_ne_zero
  · rw [imgLat_refl, fourth_power_standard_lattice, relIdx_self]; exact one_ne_zero
end Formalism.L2.Th1.Top.Inh
