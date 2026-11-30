-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.nuIn_mem_Sram_of_locLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:16:13.841129+00:00
-- url     : https://prove2.me/submissions/6c2ee080-6ba6-4a1d-9ddc-f7d5297d502e

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_00.hex_21.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_inv_mem_intW_of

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
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw
theorem _root_.solution (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) (w : D.what₂.places.Pl) (φ : (D.div.Nu u).V)
    (hφ : φ ∈ L.NuLat u) (h : LocLe (D.plEq w) 0 (L.NuLat u) (MramL D u)) : D.nuIn u φ ∈ LT.Sram D u w := by
  obtain ⟨s, hs, hm⟩ := h φ hφ
  rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hm
  have hs0 : (s : D.what₂.LL) ≠ 0 := by
    intro h0
    apply hs
    have : s = 0 := by exact_mod_cast h0
    rw [this]; exact Ideal.zero_mem _
  have h1 : D.nuIn u (s • φ) ∈ ((D.fm u).lat 0).L := hm
  refine ⟨?_, ?_⟩
  · have h2 : D.nuIn u φ =
        (⟨((s : D.what₂.LL))⁻¹, inv_mem_intW_of D w s hs⟩ : intW D.what₂.places w) • D.nuIn u (s • φ) := by
      rw [Subring.smul_def]
      show D.nuIn u φ = ((s : D.what₂.LL))⁻¹ • D.nuIn u (s • φ)
      rw [show s • φ = (s : D.what₂.LL) • φ from (algebraMap_smul D.what₂.LL s φ).symm, map_smul, smul_smul,
        inv_mul_cancel₀ hs0, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
  · have : D.nuIn u φ ∈ LinearMap.range (D.nuIn u) := ⟨φ, rfl⟩
    rw [D.nuIn_range] at this
    exact this
end Formalism.MainNotions.WeilJacquetShalikaLaw
