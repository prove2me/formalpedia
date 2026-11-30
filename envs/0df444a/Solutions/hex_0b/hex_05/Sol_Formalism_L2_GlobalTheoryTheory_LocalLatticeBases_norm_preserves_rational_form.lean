-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.norm_preserves_rational_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:21:38.423032+00:00
-- url     : https://prove2.me/submissions/4443d688-9421-4ebc-a515-12978fd00f6f

import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
import Theorems.hex_25.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_exists_integer_smul_mem_of_span_top
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_de.hex_88.Thm_UpperTheory_Reformulated_B_ClearDenominatorsLattice_exists_integer_smul_mem_of_span_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (v : (D.mem u).A.vT) (x : ((D.fm u).lat 0).V) :
    ∃ y, (D.fm u).emb 0 y = (D.mem u).A.Nm v ((D.fm u).emb 0 x) := by
  have hL : ∀ x ∈ ((D.fm u).lat 0).L, ∃ y, (D.fm u).emb 0 y = (D.mem u).A.Nm v ((D.fm u).emb 0 x) := by
    intro x hx
    choose ys _ hys using fun a => (D.fm u).rhoT_lat v a x hx
    refine ⟨∑ a, ys a, ?_⟩
    rw [map_sum]
    unfold ColumnsAtT.Nm
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => hys a
  obtain ⟨r, hr, hrx⟩ := exists_integer_smul_mem_of_span_top ((D.fm u).lat 0).L ((D.fm u).lat_good 0).2.2 x
  obtain ⟨y, hy⟩ := hL _ hrx
  have hrK : (algebraMap (𝓞 D.what₂.LL) D.what₂.LL r) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 D.what₂.LL) D.what₂.LL)]; exact hr
  refine ⟨(algebraMap (𝓞 D.what₂.LL) D.what₂.LL r)⁻¹ • y, ?_⟩
  rw [LinearMap.map_smulₛₗ, hy, ← algebraMap_smul D.what₂.LL r x, LinearMap.map_smulₛₗ, map_smul, smul_smul,
    ← map_mul, inv_mul_cancel₀ hrK, map_one, one_smul]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
