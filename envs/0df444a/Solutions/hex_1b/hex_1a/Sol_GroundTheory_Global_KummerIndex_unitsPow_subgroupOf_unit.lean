-- Prove2me | solution 1 for GroundTheory.Global.KummerIndex.unitsPow_subgroupOf_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:37:50.981551+00:00
-- url     : https://prove2.me/submissions/d5cdb07f-1491-4a8c-b99e-af29051b39f5

import Mathlib
import Definitions.hex_12.hex_11.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerKernel
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
import Theorems.hex_48.hex_10.Thm_GroundTheory_Global_KummerIndex_mem_unit_of_pow_mem_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh IdeleGroup
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K] {p : ℕ}
namespace GroundTheory.Global.KummerIndex
theorem _root_.solution (S : Set (HeightOneSpectrum (𝓞 K))) (hp : p ≠ 0) :
    (unitsPow K p).subgroupOf (S.unit K) = (powMonoidHom p : S.unit K →* S.unit K).range := by
  ext e
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_range, mem_unitsPow]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨⟨b, mem_unit_of_pow_mem_unit hp (hb ▸ e.2)⟩, Subtype.ext ?_⟩
    rw [powMonoidHom_apply, Subgroup.coe_pow]
    exact hb
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
end GroundTheory.Global.KummerIndex
