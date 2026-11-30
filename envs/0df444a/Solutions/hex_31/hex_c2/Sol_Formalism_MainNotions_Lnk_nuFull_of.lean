-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.nuFull_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:52:15.568278+00:00
-- url     : https://prove2.me/submissions/dad7fdf7-0512-4090-a697-5e4e5029e6d8

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_61.hex_cf.Thm_Formalism_MainNotions_Lnk_int_smul
import Theorems.hex_67.hex_9d.Thm_Formalism_MainNotions_Lnk_algMap_ne
import Theorems.hex_a4.hex_dd.Thm_Formalism_MainNotions_Lnk_mramSpan
import Theorems.hex_b7.hex_50.Thm_Formalism_MainNotions_Lnk_Iu_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b4.hex_50.Thm_Formalism_MainNotions_J_Iu_ne_zero
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {D : D7} {L : SizeData₂ D} (hN' : DV.NprimeDef D L) (hc : NuCommens D L) : D.NuFull := by
  intro u
  obtain ⟨hfg, c, hc0, hcM⟩ := hc u
  constructor
  ·
    obtain ⟨d, hd, hI⟩ := (DV.Iu D L u).isFractional
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    let f : (D.div.Nu u).V →ₗ[𝓞 D.what₂.LL] (D.div.Nu u).V := LinearMap.lsmul (𝓞 D.what₂.LL) (D.div.Nu u).V d
    have hinj : Function.Injective f := by
      intro x y hxy
      have h1 : d • x = d • y := hxy
      rw [int_smul d x, int_smul d y] at h1
      exact smul_right_injective _ (algMap_ne hd0) h1
    have hle : (D.div.Nu u).L.map f ≤ L.NuLat u := by
      rw [hN' u, Submodule.map_span_le]
      rintro x ⟨a, ha, y, hy, rfl⟩
      obtain ⟨z, hz⟩ := hI a ha
      show d • (a • y) ∈ L.NuLat u
      have e : d • (a • y) = z • y := by
        rw [int_smul z y, hz, smul_assoc]
      rw [e]
      exact (L.NuLat u).smul_mem _ hy
    have : Module.Finite (𝓞 D.what₂.LL) (L.NuLat u) := Module.Finite.iff_fg.2 hfg
    have : IsNoetherian (𝓞 D.what₂.LL) (L.NuLat u) := inferInstance
    have h2 := (IsNoetherian.noetherian (((D.div.Nu u).L.map f).comap (L.NuLat u).subtype)).map (L.NuLat u).subtype
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hle] at h2
    exact Submodule.fg_of_fg_map_injective f hinj h2
  ·
    obtain ⟨a0, ha0, ha⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger (Iu_ne_zero D L u)
    rw [eq_top_iff, ← mramSpan D u, Submodule.span_le]
    intro y hy
    have hmem : (algebraMap (𝓞 D.what₂.LL) D.what₂.LL a0) • (c • y) ∈ (D.div.Nu u).L := by
      rw [hN' u]
      exact Submodule.subset_span ⟨_, ha, c • y, hcM y hy, rfl⟩
    have e : y = ((algebraMap (𝓞 D.what₂.LL) D.what₂.LL a0) * (algebraMap (𝓞 D.what₂.LL) D.what₂.LL c))⁻¹ •
        ((algebraMap (𝓞 D.what₂.LL) D.what₂.LL a0) • (c • y)) := by
      rw [int_smul c y, smul_smul, smul_smul, mul_assoc,
        inv_mul_cancel₀ (mul_ne_zero (algMap_ne ha0) (algMap_ne hc0)), one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end Formalism.MainNotions.Lnk
