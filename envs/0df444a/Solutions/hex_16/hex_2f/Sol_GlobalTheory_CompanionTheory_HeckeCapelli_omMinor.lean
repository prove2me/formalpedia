-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCapelli.omMinor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:30.306975+00:00
-- url     : https://prove2.me/submissions/de8d6ba4-1cb6-447d-8fd8-18c7ac721c5b

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_60.hex_ca.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantEqualityStatement
import Definitions.hex_2d.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OmegaMinor
import Theorems.hex_31.hex_c4.Thm_GlobalTheory_CompanionTheory_HeckeCapelli_capelli_entry_apply
import Theorems.hex_65.hex_0b.Thm_GlobalTheory_CompanionTheory_HeckeCapelli_capelli_component
import Theorems.hex_ad.hex_1c.Thm_GlobalTheory_T_QuantumDeterminantEquality
import Theorems.hex_0c.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelliExpand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCapelli
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli (cminor capelliC capEntry capelliExpand)
namespace GlobalTheory.CompanionTheory.HeckeCapelli
theorem _root_.solution : OmMinor := by
  intro m X x
  rw [GlobalTheory.T.QuantumDeterminantEquality (m + 1) X.V X.E x]
  refine LinearMap.ext fun f => funext fun b => ?_
  have h := capelli_component X x f b
  simp only [capelli_entry_apply, smul_add, sum_add_distrib] at h
  simp only [LinearMap.compLeft_apply, Function.comp_apply, ← h]
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Pi.add_apply, Pi.smul_apply, om_apply]
  simp only [minorOp, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine (add_comm _ _).trans ?_
  congr 1
  · exact sum_comm
  · rw [sum_comm]
    simp [smul_sum, smul_comm x]
end GlobalTheory.CompanionTheory.HeckeCapelli
