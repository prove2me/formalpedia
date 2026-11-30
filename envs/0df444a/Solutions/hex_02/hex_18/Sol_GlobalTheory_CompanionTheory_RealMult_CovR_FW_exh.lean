-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.CovR.FW_exh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:17:11.804319+00:00
-- url     : https://prove2.me/submissions/ec7d44a0-5576-40cc-ae52-4de99ec9f93d

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_8d.hex_9f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_GeneralizedVermaModulePolynomial
import Definitions.hex_12.hex_a6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreAnnApply
import Definitions.hex_4d.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MemFiltOfWords
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_b7.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverByAcyclicPair
import Theorems.hex_dc.hex_1c.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_tmul_mem_FW
import Theorems.hex_24.hex_f5.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_FW_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_52.hex_b6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_euler_filt
import Theorems.hex_9f.hex_1a.Thm_GlobalTheory_CompanionTheory_DSICKoszul_homotopy_ring
import Theorems.hex_0d.hex_c6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_mem_filt_succ
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.CovR
open GlobalTheory.CompanionTheory.RealMult
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.DSICKoszul (homotopy_ring filt mem_filt_succ euler_filt)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
namespace GlobalTheory.CompanionTheory.RealMult.CovR
theorem _root_.solution (Fil : ℕ → Submodule ℂ Z) (hm : Monotone Fil) (he : ∀ z, ∃ k, z ∈ Fil k) (t : Z ⊗[ℂ] Z) :
    ∃ k, t ∈ FW Fil k := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | tmul z w =>
    obtain ⟨k, hk⟩ := he z
    obtain ⟨l, hl⟩ := he w
    exact ⟨k + l, tmul_mem_FW Fil hk hl le_rfl⟩
  | add p q hp hq =>
    obtain ⟨k, hk⟩ := hp
    obtain ⟨l, hl⟩ := hq
    exact ⟨max k l, Submodule.add_mem _ (FW_mono Fil (le_max_left _ _) hk) (FW_mono Fil (le_max_right _ _) hl)⟩
end GlobalTheory.CompanionTheory.RealMult.CovR
