-- Prove2me | solution 1 for Formalism.L2.Ker.fg_of_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:45:29.568864+00:00
-- url     : https://prove2.me/submissions/e2332d63-b060-421c-8254-17dab42e56d8

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (M L : Submodule (𝓞 E) W) (hL : L.FG) (ν : 𝓞 E) (hν : ν ≠ 0) (h : ∀ x ∈ M, ν • x ∈ L) : M.FG := by
  have hno : IsNoetherian (𝓞 E) L := isNoetherian_of_fg_of_noetherian L hL
  have h1 : (M.map (ν • (LinearMap.id : W →ₗ[𝓞 E] W))).FG :=
    isNoetherian_submodule.1 hno _ (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  refine Submodule.fg_of_fg_map_injective _ ?_ h1
  intro x y hxy
  have h2 : ν • x = ν • y := hxy
  rw [← IsScalarTower.algebraMap_smul E ν x, ← IsScalarTower.algebraMap_smul E ν y] at h2
  exact smul_right_injective W (fun h0 => hν ((FaithfulSMul.algebraMap_injective (𝓞 E) E) (by rw [h0, map_zero]))) h2
end Formalism.L2.Ker
