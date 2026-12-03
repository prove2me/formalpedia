-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.relIndex_diagLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:59:59.852166+00:00
-- url     : https://prove2.me/submissions/d545e69b-34f7-45c7-aa7a-357a80515b65

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_f5.hex_7f.Thm_Formalism_MainNotions_Gaps_LevGap_mem_diagLat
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


attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]
variable (σ : E →+* E)
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {b : n → E} (hb : ∀ i, b i ≠ 0) (c : n → 𝓞 E) :
    (diagLat fun i => b i * (c i : E)).toAddSubgroup.relIndex (diagLat b).toAddSubgroup =
      ∏ i, Ideal.absNorm (Ideal.span {c i}) := by
  have h1 : (diagLat b).toAddSubgroup = (⊤ : AddSubgroup (n → 𝓞 E)).map (diagMap b).toAddMonoidHom := by
    ext x
    simp [diagLat, LinearMap.mem_range]
  have h2 : (diagLat fun i => b i * (c i : E)).toAddSubgroup.comap (diagMap b).toAddMonoidHom =
      (Submodule.pi Set.univ fun i => Ideal.span {c i}).toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, mem_diagLat, Submodule.mem_pi,
      Set.mem_univ, true_implies, Ideal.mem_span_singleton', LinearMap.toAddMonoidHom_coe,
      diagMap_apply]
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, RingOfIntegers.ext ?_⟩
      rw [mul_assoc] at hu
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul, mul_comm]
      exact (mul_left_cancel₀ (hb i) hu).symm
    · rintro ⟨u, hu⟩
      exact ⟨u, by rw [← hu, RingOfIntegers.coe_eq_algebraMap, map_mul]; ring⟩
  rw [h1, ← AddSubgroup.relIndex_comap, AddSubgroup.relIndex_top_right, h2]
  change Submodule.cardQuot _ = _
  rw [Submodule.cardQuot_apply, Nat.card_congr (Submodule.quotientPi _).toEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
end Formalism.MainNotions.Gaps.LevGap
