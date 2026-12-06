-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.exact_quo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:25.50962+00:00
-- url     : https://prove2.me/submissions/4276716b-b51c-4ab0-be23-98d1b85ad672

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp
import Theorems.hex_69.hex_f0.Thm_GlobalTheory_CompanionTheory_QredFlat_B_ker
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
namespace GlobalTheory.CompanionTheory.QredFlat
theorem _root_.solution (D : Cx.{1} W) (l m : ℕ) (hF : FlatL l m D)
    (hE : ∀ n (x : D.X n), D.d n x = 0 → x ∈ D.B n) :
    ∀ n c, c ≤ m → ∀ x : D.X n, D.d n x ∈ lpow (W := W) l (D.X (n + 1)) c →
      ∃ u : D.X n, ∃ v ∈ D.B n, x = ((l : W) ^ c) • u + v := by
  have key : ∀ n c, c ≤ m → ∀ x : D.X n, D.d n x ∈ lpow (W := W) l (D.X (n + 1)) c →
      D.d n (((l : W) ^ (m - c)) • x) = 0 := by
    intro n c hc x hx
    obtain ⟨y, hy⟩ := mem_lp.1 hx
    rw [map_smul, ← hy, smul_smul, ← pow_add, Nat.sub_add_cancel hc]
    exact (hF (n + 1)).1 y
  intro n
  induction n with
  | zero =>
    intro c hc x hx
    have h0 : ((l : W) ^ (m - c)) • x = 0 := hE 0 _ (key 0 c hc x hx)
    obtain ⟨u, hu⟩ := mem_lp.1 ((hF 0).2 c (m - c) (by omega) x h0)
    exact ⟨u, 0, Submodule.zero_mem _, by rw [add_zero, hu]⟩
  | succ n ih =>
    intro c hc x hx
    obtain ⟨w, hw⟩ := hE (n + 1) _ (key (n + 1) c hc x hx)
    have hw' : D.d n w = ((l : W) ^ (m - c)) • x := hw
    obtain ⟨u, v, hv, e⟩ := ih (m - c) (Nat.sub_le _ _) w (by rw [hw']; exact mem_lp.2 ⟨x, rfl⟩)
    have hd : D.d n w = ((l : W) ^ (m - c)) • D.d n u := by
      rw [e, map_add, B_ker D n v hv, add_zero, map_smul]
    have h1 : ((l : W) ^ (m - c)) • (x - D.d n u) = 0 := by
      rw [smul_sub, ← hw', hd, sub_self]
    obtain ⟨t, ht⟩ := mem_lp.1 ((hF (n + 1)).2 c (m - c) (by omega) _ h1)
    exact ⟨t, D.d n u, ⟨u, rfl⟩, by rw [ht]; abel⟩
end GlobalTheory.CompanionTheory.QredFlat
