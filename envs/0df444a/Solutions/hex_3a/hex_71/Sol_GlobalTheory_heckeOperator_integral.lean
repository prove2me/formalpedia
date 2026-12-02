-- Prove2me | solution 1 for GlobalTheory.heckeOperator_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:23:07.507155+00:00
-- url     : https://prove2.me/submissions/85f7ffa2-a408-4a8e-90c3-9f2861737e97

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_1a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableConjRangeGLSubringStatement
import Definitions.hex_58.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicIntegersQuotPrimePowOfFiniteDimStatement
import Definitions.hex_9d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicTensorUnramifiedIntegersQuotPrimePowStatement
import Definitions.hex_b9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicPowMulMemTensorUnramifiedIntegersStatement
import Definitions.hex_7d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPiStatement
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_HeckeP_inclG_mem_KHT_iff
import Theorems.hex_48.hex_58.Thm_GlobalTheory_HeckeP_gl_one_map_conj
import Theorems.hex_9b.hex_33.Thm_GlobalTheory_HeckeP_Kres_commensurable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_81.hex_4e.Thm_GlobalTheory_LKRes_Model_sigHT_KHT
import Theorems.hex_a8.hex_73.Thm_P2M_GlobalTheory_T_commensurable_map_conj_prod_pi__e6a89dc2e68e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory.HeckeP
namespace GlobalTheory
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (r : ℕ), 0 < r →
      (∀ g : Gr G r, Subgroup.Commensurable ((KHT p G.m G.n r G.Fw).map (MulAut.conj g).toMonoidHom)
        (KHT p G.m G.n r G.Fw)) ∧
      (KHT p G.m G.n r G.Fw).comap (inclG G r) = Kp0 G ∧
      (KHT p G.m G.n r G.Fw).map (sigG G r) ≤ KHT p G.m G.n r G.Fw := by
  intro p _ G r hr
  refine ⟨fun g => ?_, ?_, ?_⟩
  · unfold KHT
    exact GlobalTheory.T.commensurable_map_conj_prod_pi' _ _ g (by rw [gl_one_map_conj])
      (fun i => Kres_commensurable p (G.Fw i) G.n r hr (g.2 i))
  · ext x
    rw [Subgroup.mem_comap, Kp0, Subgroup.mem_comap, inclG_mem_KHT_iff, inclG_mem_KHT_iff]
  · rintro _ ⟨x, hx, rfl⟩
    exact GlobalTheory.LKRes.Model.sigHT_KHT p _ _ _ _ x hx
end GlobalTheory
