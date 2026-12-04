-- Prove2me | solution 1 for GlobalTheory.ThetaGLLayer.exists_chain_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:58.964459+00:00
-- url     : https://prove2.me/submissions/a8cb2cfe-7dae-4282-9cb7-e0a810087ed8

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_fa.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotientStatement
import Definitions.hex_2b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRankSubmoduleChainBounded
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLRank GlobalTheory.SmGL
open GlobalTheory GlobalTheory.ThetaGLLayer
namespace GlobalTheory.ThetaGLLayer
theorem _root_.solution {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    ∃ L : ℕ, ∀ (r : ℕ) (s : Fin r → Submodule R M), StrictMono s → r ≤ L := by
  refine ⟨(Module.length R M).toNat + 1, fun r s hs => ?_⟩
  rcases r with _ | r
  · exact Nat.zero_le _
  let p : LTSeries (Submodule R M) := ⟨r, s, fun i => hs Fin.castSucc_lt_succ⟩
  have h1 : (r : ℕ∞) ≤ Module.length R M := by
    rw [Module.length_eq_height]
    exact (Order.length_le_height_last (p := p)).trans (Order.height_mono le_top)
  have h2 : Module.length R M ≠ ⊤ := Module.length_ne_top_iff.2 h
  have h3 : r ≤ (Module.length R M).toNat := by
    rw [← ENat.coe_le_coe, ENat.coe_toNat h2]; exact h1
  omega
end GlobalTheory.ThetaGLLayer
