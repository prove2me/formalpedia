-- Prove2me | solution 2 for P2M_CrystallineSemistableComparison_HT_H2_Hyp_hom__380c40ad3c39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:24:46.552909+00:00
-- url     : https://prove2.me/submissions/bdb93f0d-446c-43b1-af10-7d369ac3261d

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
import Theorems.hex_02.hex_f3.Thm_CrystallineSemistableComparison_HT_H2_co_hom
import Theorems.hex_63.hex_b4.Thm_CrystallineSemistableComparison_HT_H2_Hyp_gam_eq
import Theorems.hex_79.hex_be.Thm_CrystallineSemistableComparison_HT_H2_Hyp_rho
import Theorems.hex_c5.hex_13.Thm_CrystallineSemistableComparison_HT_H2_ACo_hom
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K}
variable (S : ∀ m, Lv Y (m + 1))
variable {S}
open CrystallineSemistableComparison.HT.H2.Hyp
variable (H : Hyp S) {M : Model l K} (hM : M.Sm)
include H hM
namespace CrystallineSemistableComparison.HT.H2.Hyp
theorem _root_.solution {N : Model l K} (hN : N.Sm) {sΛ : Y.Λ →+* Y.Λ} {sn : ∀ n, Y.R n →+* Y.R n} {sC : ℂ_[l] →+* ℂ_[l]} {c : ℂ_[l]} {r j : ℕ}
    (h : LHom (S r) (S r) sΛ sn sC c) (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p)
    (mm : ∀ n, GlobalTheory.LogCris.Mor (Y.L N n) (Y.L M n) (sn n))
    (hpt : ∀ (n : ℕ) (B₀ : CommRingCat.{0}) (y : (Y.L M n).Pt.obj B₀), ((mm n).pt.app B₀ y).1.2 = (show Spec B₀ ⟶ M.X from y.1.2) ≫ u)
    {x : Y.Fam N r j} (hx : CB.Comp x) (x' : Y.Fam M r j) (hx' : CB.Comp x')
    (hc : ∀ n a, sn n (Y.c n a) = Y.c n (sΛ a)) (e : ∀ n, x' n = (pdOm (mm n) sΛ (hc n) r).pull j (x n))
    (a : ℕ) (φ : Module.Dual K (Hdg M.q a j)) :
    gam S x' a φ = c ^ (r - a) * sC (gam S x a (φ ∘ₗ pullH (Model.genMap u hu) (Model.genMap_q u hu) a j)) := by
  obtain ⟨w, hw⟩ := H.rho hN le_rfl hx
  have h1 := H.hom h u hu mm hpt r j x w hw
  obtain rfl : x' = fun n => (pdOm (mm n) sΛ (h.cris n) r).pull j (x n) := funext e
  rw [H.gam_eq hM le_rfl hx' h1, H.gam_eq hN le_rfl hx hw]
  exact co_hom H.co H.mu h hM hN u hu j r.lt_succ_self w a φ
end CrystallineSemistableComparison.HT.H2.Hyp
