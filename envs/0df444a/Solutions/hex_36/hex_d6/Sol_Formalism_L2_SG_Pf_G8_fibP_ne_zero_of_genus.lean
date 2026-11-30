-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G8.fibP_ne_zero_of_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:19:43.855214+00:00
-- url     : https://prove2.me/submissions/ae1e25b7-7337-4c74-87fb-48609e63fe30

import Mathlib
import Definitions.hex_63.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibSEqSingleton
import Definitions.hex_54.hex_65.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLocReps
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_48.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibPNeZeroOfGenus
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_SG_Pf_G8_isLatIn_cut
import Theorems.hex_76.hex_b3.Thm_Formalism_L2_SG_Pf_G8_fibP_ne_zero_iff
import Theorems.hex_10.hex_b1.Thm_Formalism_L2_SG_Pf_G8_fibP_congr
import Theorems.hex_f7.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_gmap_locF
import Theorems.hex_53.hex_c5.Thm_Formalism_L2_SG_Pf_G6_fibP_gmap
import Theorems.hex_3a.hex_bf.Thm_Formalism_L2_SG_Pf_G8_locF_mem_fibS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G8
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.SG.Pf.G8
theorem _root_.solution (hF : IsFixF K F) {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm)
    (hnd : Nondeg h) {U : Submodule K V} (hUc : IsCompl U (orthK h U)) {M : Submodule (𝓞 K) V}
    (hM : IsLatIn U M) {Λ₀ : Submodule (𝓞 K) V} (hΛ₀ : Λ₀ ∈ GlueSet h U M) {T : Submodule (𝓞 K) V}
    (hg : SameGenusFix (F := F) h U (Λ₀ ⊓ (orthK h U).restrictScalars (𝓞 K)) T)
    {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) : fibP h U 𝔭 M T ≠ 0 := by
  obtain ⟨g, hg, he⟩ := hg 𝔭 h𝔭
  have hT₀ := isLatIn_cut hΛ₀.1 (orthK h U)
  rw [← fibP_congr h U 𝔭 M (show locF 𝔭 (Formalism.HermitianLatticesTheory.gmap g (Λ₀ ⊓ (orthK h U).restrictScalars (𝓞 K))) = locF 𝔭 T
      by rw [← LocalizedFibreSets.gmap_locF, he]), G6.fibP_gmap hM 𝔭 _ hg,
    fibP_ne_zero_iff hF hs hnd hUc hM hT₀ h𝔭]
  exact ⟨_, locF_mem_fibS hF hΛ₀.1 hΛ₀.2.1 hΛ₀.2.2 rfl h𝔭⟩
end Formalism.L2.SG.Pf.G8
