-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.UnimodularLocalization.exists_lattice_of_fibLoc_ne_zero_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:50:47.742327+00:00
-- url     : https://prove2.me/submissions/3b99a8f8-4902-48b3-90fd-299c2e5cf029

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
import Theorems.hex_c8.hex_8f.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_isIntegralLat_cut
import Theorems.hex_02.hex_cd.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_vd_cut_eq_zero
import Theorems.hex_44.hex_da.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_vd_gmap
import Theorems.hex_e4.hex_e3.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_isIntegralLat_gmap
import Theorems.hex_b8.hex_d7.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_exists_of_fibLoc_ne_zero
import Theorems.hex_a4.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_isLattice_gmap
import Theorems.hex_17.hex_18.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_isLattice_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F)
    (hs : h.IsSymm) (hd : IsTotPosDef h) (S : VecSplit h h') {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F} (hn : h S.x₀ S.x₀ = algebraMap F K (n : F))
    (hvL : vd h L 𝔭 = 0) (hvn : vF 𝔭 n = 0)
    {T : Submodule (𝓞 K) V'} (hT : fibLoc S L 𝔭 T ≠ 0) :
    ∃ C : Submodule (𝓞 K) V', Submodule.IsLattice K C ∧ Formalism.HermitianLatticesTheory.IsIntegralLat h' C ∧
      vd h' C 𝔭 = 0 ∧ locF 𝔭 C = locF 𝔭 T := by
  obtain ⟨g, hg, hx, e⟩ := exists_of_fibLoc_ne_zero S hT
  exact ⟨_, StabilizerLattices.isLattice_cut S (LocalizedFibreSets.isLattice_gmap g hL),
    isIntegralLat_cut S (isIntegralLat_gmap hg hLi),
    vd_cut_eq_zero hK hF hs hd S (LocalizedFibreSets.isLattice_gmap g hL) (isIntegralLat_gmap hg hLi) h𝔭 hn
      (by rw [vd_gmap hg, hvL]) hvn hx, e⟩
end Formalism.HermitianLattices.Ext.L3.UnimodularLocalization
