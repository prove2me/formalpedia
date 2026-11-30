-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.Cell.exists_F_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:41:03.421598+00:00
-- url     : https://prove2.me/submissions/f2fb1b1f-7cdf-4076-bbef-18d67e70e033

import Definitions.hex_ef.hex_47.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CongrPIffInI
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_2b.hex_11.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsNearRepresentation
import Theorems.hex_12.hex_c2.Thm_Formalism_HermitianLattices_Ext_L3_NormLifting_conjO_conjO
import Theorems.hex_49.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_exists_smul_mem
import Theorems.hex_37.hex_da.Thm_Formalism_HermitianLattices_Ext_L3_WA_conjO_conjO
import Theorems.hex_8d.hex_6e.Thm_Formalism_HermitianLattices_Ext_L3_conjO_conjO
import Theorems.hex_a9.hex_6b.Thm_Formalism_HermitianLattices_Ext_L3_conjO_eq_iff_mem_range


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
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.Cell
open LocalSpans idealPowerSpanBounds localizedQuotients WCA
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "κ" => algebraMap (𝓞 K) K
variable {𝔭 : Ideal (𝓞 F)} {A : Submodule (𝓞 K) V}
namespace Formalism.HermitianLattices.Ext.L3.Cell
theorem _root_.solution (hF : IsFixF K F) {Λ : Submodule (𝓞 K) V} (hΛ : Submodule.IsLattice K Λ)
    (v : V) : ∃ s : 𝓞 F, s ≠ 0 ∧ ι s • v ∈ Λ := by
  obtain ⟨r, hr, hrv⟩ := StabilizerLattices.exists_smul_mem hΛ v
  obtain ⟨s, hs⟩ := (conjO_eq_iff_mem_range hF (conjO K r * r)).1 (by
    rw [map_mul, conjO_conjO, mul_comm])
  refine ⟨s, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hs
    rcases mul_eq_zero.1 hs.symm with h0 | h0
    · apply hr
      rw [← conjO_conjO r, h0, map_zero]
    · exact hr h0
  · rw [hs, mul_smul]
    exact Λ.smul_mem _ hrv
end Formalism.HermitianLattices.Ext.L3.Cell
