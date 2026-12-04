-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.latT_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:40:13.765539+00:00
-- url     : https://prove2.me/submissions/ac2edd7c-461c-4c79-87dc-e23f315fbfa4

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Theorems.hex_3c.hex_46.Thm_Formalism_MainNotions_Gaps_LevGap_relIndex_diagLat
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_05.hex_1d.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_ne
import Theorems.hex_74.hex_0b.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_ne_zero
import Theorems.hex_62.hex_1e.Thm_Formalism_MainNotions_Gaps_LevGap_pz_ne_zero
import Theorems.hex_ad.hex_9b.Thm_Formalism_MainNotions_Gaps_LevGap_span_dualSet_latT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c


attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]
variable (σ : E →+* E) {i0 : n} {pz : 𝓞 E} {T : ℕ}
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (hT : T ≠ 0) (hpz : (pz : E) * σ (pz : E) = (T : E)) :
    (latT i0 pz).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (dualSet σ 1 (latT i0 pz))).toAddSubgroup =
        T ^ Module.finrank ℚ E := by
  have hz := pz_ne_zero σ hT hpz
  have hs : σ (pz : E) ≠ 0 := (map_ne_zero σ).2 hz
  have h1 : latT i0 pz = diagLat fun i => vecAt i0 (σ (pz : E))⁻¹ i *
      ((Function.update (fun _ => (1 : 𝓞 E)) i0 (T : 𝓞 E) i : 𝓞 E) : E) := by
    rw [latT]
    congr 1
    funext i
    by_cases hi : i = i0
    · subst hi
      rw [vecAt_same, vecAt_same, Function.update_self, RingOfIntegers.coe_eq_algebraMap,
        RingOfIntegers.coe_eq_algebraMap, map_natCast, ← hpz]
      field_simp
    · rw [vecAt_ne hi, vecAt_ne hi, Function.update_of_ne hi, RingOfIntegers.coe_eq_algebraMap,
        map_one, one_mul]
  rw [span_dualSet_latT σ hz]
  conv_lhs => rw [h1]
  rw [relIndex_diagLat (vecAt_ne_zero (inv_ne_zero hs)), Finset.prod_eq_single i0]
  · rw [Function.update_self, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  · intro j _ hj
    rw [Function.update_of_ne hj, Ideal.span_singleton_one, Ideal.absNorm_top]
  · intro hi
    exact absurd (Finset.mem_univ i0) hi
end Formalism.MainNotions.Gaps.LevGap
