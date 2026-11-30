-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLB.isLB_normLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:21.327885+00:00
-- url     : https://prove2.me/submissions/ffa3ef24-faad-4f9b-9205-65cf0d65424f

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_ec.hex_7b.Thm_GlobalTheory_CompanionTheory_NormLB_Frame_div_self
import Theorems.hex_06.hex_29.Thm_GlobalTheory_CompanionTheory_NormLB_Frame_div_mul_div
import Theorems.hex_c0.hex_b8.Thm_GlobalTheory_CompanionTheory_NormLB_normLB_res_g
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}
variable (q : X ⟶ Y) (N : ∀ V : Y.Opens, Γ(X, q ⁻¹ᵁ V) →* Γ(Y, V))
variable {q N}
namespace GlobalTheory.CompanionTheory.NormLB
theorem _root_.solution (hN : NormRes q N) (hL : L.IsLB) (hc : ∀ y : Y, ∃ c : (normLB q N hL).ι, y ∈ c.1) :
    (normLB q N hL).IsLB where
  cover := top_le_iff.1 fun y _ => Opens.mem_iSup.2 (hc y)
  g_self c := (normLB_res_g hN hL c c _).trans (by rw [Frame.div_self, map_one])
  cocycle c₁ c₂ c₃ := (congrArg₂ (· * ·) (normLB_res_g hN hL c₁ c₂ _) (normLB_res_g hN hL c₂ c₃ _)).trans
    (((map_mul _ _ _).symm.trans (congrArg _ (Frame.div_mul_div hL _ _ _ _ _ _))).trans
      (normLB_res_g hN hL c₁ c₃ _).symm)
end GlobalTheory.CompanionTheory.NormLB
