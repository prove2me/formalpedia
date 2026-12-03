-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.UnimodularLocalization.vd_cut_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:18.520318+00:00
-- url     : https://prove2.me/submissions/79388ea5-3fe2-442a-9023-a9ce92c1952b

import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_0f.hex_77.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AlgebraMapIntCastSmul
import Definitions.hex_73.hex_48.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LamGEqOneOfOrtho
import Definitions.hex_fc.hex_63.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NkCountLocF
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_b2.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeOfFibLocNeZeroGood
import Theorems.hex_59.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_loc_eq_loc_adjoin_cut
import Theorems.hex_ac.hex_80.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_unimod_of_unimod_adjoin
import Theorems.hex_c8.hex_8f.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_isIntegralLat_cut
import Theorems.hex_41.hex_26.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_locR_eq_locF
import Theorems.hex_73.hex_ed.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_inv_mem_locF_one
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_da.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_exists_max_over
import Theorems.hex_7d.hex_23.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_notMem_of_vF_zero
import Theorems.hex_17.hex_18.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_isLattice_cut
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_50.hex_70.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isSymm
import Theorems.hex_07.hex_c7.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isTotPosDef
import Theorems.hex_57.hex_1f.Thm_Formalism_HermitianLattices_Ext_L3_isUnimodularAt_iff_vd
import Theorems.hex_90.hex_02.Thm_Formalism_HermitianLattices_Ext_L3_isUnimodularAt_of_loc_eq
import Theorems.hex_69.hex_38.Thm_Formalism_HermitianLattices_Ext_L3_locF_eq_loc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module Formalism.HermitianLattices.Ext.L3.SplitA
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm)
    (hd : IsTotPosDef h) (S : VecSplit h h') {B : Submodule (𝓞 K) V}
    (hB : Submodule.IsLattice K B) (hBi : Formalism.HermitianLatticesTheory.IsIntegralLat h B) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F} (hn : h S.x₀ S.x₀ = algebraMap F K (n : F))
    (hvB : vd h B 𝔭 = 0) (hvn : vF 𝔭 n = 0) (hx : S.x₀ ∈ locF 𝔭 B) :
    vd h' (S.cut B) 𝔭 = 0 := by
  obtain ⟨P, hP, rfl⟩ := LocalizedFibreSets.exists_max_over (K := K) h𝔭
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact S.hx₀ (by rw [hn]; simp)
  rw [← isUnimodularAt_iff_vd hK hF hs hd hB hBi hP] at hvB
  rw [← isUnimodularAt_iff_vd hK hF (S.isSymm hs) (S.isTotPosDef hd) (StabilizerLattices.isLattice_cut S hB)
    (isIntegralLat_cut S hBi) hP]
  apply unimod_of_unimod_adjoin hs S
  rw [locF_eq_loc hK hF hP] at hx
  have hn' : (h S.x₀ S.x₀)⁻¹ ∈ Formalism.HermitianLatticesTheory.locR (K := K) P := by
    rw [locR_eq_locF hK hF hP, hn]
    exact inv_mem_locF_one h𝔭 hn0 (LocalizedFibreSets.notMem_of_vF_zero h𝔭 hn0 hvn)
  rwa [← isUnimodularAt_of_loc_eq P (loc_eq_loc_adjoin_cut S hP.isPrime hBi hx hn')]
end Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
