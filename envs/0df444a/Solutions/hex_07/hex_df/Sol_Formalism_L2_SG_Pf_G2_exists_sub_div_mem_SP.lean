-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G2.exists_sub_div_mem_SP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:44:36.235949+00:00
-- url     : https://prove2.me/submissions/22d9a5d0-3f72-485e-a742-e3bca80998a2

import Mathlib
import Definitions.hex_a4.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SameGenusFix
import Definitions.hex_4b.hex_dd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SpanPowMulLe
import Definitions.hex_cc.hex_6a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLocalData
import Definitions.hex_3a.hex_c4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulOfMemSmulLocF
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_8e.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsSubDivMemSP
import Theorems.hex_ee.hex_8b.Thm_Formalism_L2_SG_Pf_G2_exists_inv_mod
import Theorems.hex_53.hex_c6.Thm_Formalism_L2_SG_Pf_G2_div_mem_SP_iff
import Theorems.hex_46.hex_8d.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_mem_SP
import Theorems.hex_8f.hex_09.Thm_Formalism_HermitianLattices_Ext_L3_HU_mem_SP
import Theorems.hex_26.hex_14.Thm_Formalism_HermitianLattices_Ext_L3_NormLifting_exists_inv_mod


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G2
open Formalism.HermitianLattices.Ext.L3
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
namespace Formalism.L2.SG.Pf.G2
theorem _root_.solution {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {a : 𝓞 F} (ha : a ≠ 0) {r : K}
    (hr : haveI := h𝔭.isPrime; r ∈ HU.SP K 𝔭) :
    haveI := h𝔭.isPrime
    ∃ z : 𝓞 K, (r - jK z) / jK (ι a) ∈ HU.SP K 𝔭 := by
  have := h𝔭.isPrime
  obtain ⟨t, ht, w, hw⟩ := HU.mem_SP.1 hr
  obtain ⟨u, hu⟩ := exists_inv_mod h𝔭 ht (vF 𝔭 a)
  refine ⟨ι u * w, ?_⟩
  have h1 : jK (ι (1 - t * u)) / jK (ι a) ∈ HU.SP K 𝔭 :=
    (div_mem_SP_iff h𝔭 ha _).2 (localizedQuotients.ι_mem_pow hu)
  have e : (r - jK (ι u * w)) / jK (ι a) = r * (jK (ι (1 - t * u)) / jK (ι a)) := by
    rw [map_mul, hw, map_sub, map_mul, map_one, map_sub, map_mul, map_one]
    ring
  rw [e]
  exact Subring.mul_mem _ hr h1
end Formalism.L2.SG.Pf.G2
