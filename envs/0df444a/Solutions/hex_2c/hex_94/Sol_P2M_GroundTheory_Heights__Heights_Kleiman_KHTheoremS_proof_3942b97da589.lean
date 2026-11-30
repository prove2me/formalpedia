-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_proof_3942b97da589
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:49.7065+00:00
-- url     : https://prove2.me/submissions/afdff967-0ede-46c8-8d51-496ef69388ee

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
import Theorems.hex_7f.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_all_264e38535b76
import Theorems.hex_1d.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_onto_1531ccf341b8
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_3c.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechTop_full_a79b334ef4b9
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace KHTheoremS
theorem _root_.solution (hFree : KH.TheoremSFreeStatement) (hSES : KH.CechSESStatement)
    (hPF : KH.PrimeFiltStatement) : KH.TheoremSStatement := by
  intro S _ K _ _ ι _ _ M _ _ _ _ 𝓜 hS hfin hgr
  have hFV := fun n => KHTheoremS.finVanAt_all (ι := ι) hFree hSES hPF hS n M 𝓜 hfin hgr
  obtain ⟨c₃, h₃⟩ := KHTheoremS.onto hFree hSES hPF hS M 𝓜 hfin hgr
  refine ⟨fun c n => (hFV n).1 c, ?_, ⟨c₃, h₃⟩, ?_⟩
  ·
    have hb : ∀ B : ℕ, ∃ c₀ : ℤ, ∀ (c : K → ℤ) (n : ℕ), 1 ≤ n → n ≤ B → (∀ k, c₀ ≤ c k) →
        Subsingleton (KH.cechHc ι 𝓜 c n) := by
      intro B
      induction B with
      | zero => exact ⟨0, fun c n h1 h2 _ => absurd h2 (by omega)⟩
      | succ B ih =>
        obtain ⟨c₀, h₀⟩ := ih
        obtain ⟨c₁, h₁⟩ := (hFV (B + 1)).2 (by omega)
        refine ⟨max c₀ c₁, fun c n h1 h2 hc => ?_⟩
        rcases Nat.lt_or_ge n (B + 1) with h | h
        · exact h₀ c n h1 (by omega) fun k => le_of_max_le_left (hc k)
        · rw [show n = B + 1 by omega]
          exact h₁ c fun k => le_of_max_le_right (hc k)
    obtain ⟨c₀, h₀⟩ := hb (∑ k, (Fintype.card (ι k) - 1))
    refine ⟨c₀, fun c n h1 hc => ?_⟩
    rcases Nat.lt_or_ge (∑ k, (Fintype.card (ι k) - 1)) n with h | h
    · exact KHCechTop.full S K ι M 𝓜 c n h
    · exact h₀ c n h1 h hc
  ·

    intro d
    have : IsNoetherianRing (MRingOver S ι) := inferInstance
    let c₁ : ℕ := (c₃ + ∑ k, |d k|).toNat
    let diag : M →ₗ[MRingOver S ι] KH.CechC S ι M 0 :=
      LinearMap.pi fun I => LocalizedModule.mkLinearMap (KH.cellMon S I.1) M
    let Z : ℕ → Submodule S (KH.CechC S ι M 0) := fun c => KH.cechZc ι 𝓜 (d + fun _ => (c : ℤ)) 0
    have hZfg : ∀ c, (Submodule.span (MRingOver S ι) (Z c : Set (KH.CechC S ι M 0))).FG := by
      intro c
      have h0 : (KH.cechBc ι 𝓜 (d + fun _ => (c : ℤ)) 0).comap (Z c).subtype = ⊥ := by
        show (⊥ : Submodule S _).comap (Z c).subtype = ⊥
        rw [Submodule.comap_bot, Submodule.ker_subtype]
      have hfinZ : Module.Finite S (Z c) := by
        have := (hFV 0).1 (d + fun _ => (c : ℤ))
        exact Module.Finite.equiv (Submodule.quotEquivOfEqBot _ h0)
      obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hfinZ
      refine ⟨s, ?_⟩
      rw [← hs, Submodule.span_span_of_tower]
    have hle : Submodule.span (MRingOver S ι) (⋃ c : ℕ, (Z c : Set (KH.CechC S ι M 0))) ≤
        (⨆ c : Fin c₁, Submodule.span (MRingOver S ι) (Z c : Set (KH.CechC S ι M 0))) ⊔ LinearMap.range diag := by
      rw [Submodule.span_le]
      intro z hz
      obtain ⟨c, hzc⟩ := Set.mem_iUnion.mp hz
      rcases Nat.lt_or_ge c c₁ with h | h
      · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (⟨c, h⟩ : Fin c₁) (Submodule.subset_span hzc))
      · refine Submodule.mem_sup_right ?_
        have hc : ∀ k, c₃ ≤ d k + (c : ℤ) := by
          intro k
          have h1 : |d k| ≤ ∑ l, |d l| := Finset.single_le_sum (fun l _ => abs_nonneg (d l)) (Finset.mem_univ k)
          have h2 := neg_abs_le (d k)
          have h3 : c₃ + ∑ l, |d l| ≤ (c : ℤ) := by
            have := Int.self_le_toNat (c₃ + ∑ l, |d l|)
            have h4 : ((c₁ : ℕ) : ℤ) ≤ (c : ℤ) := by exact_mod_cast h
            simp only [c₁] at h4
            linarith
          linarith
        obtain ⟨m, -, hm⟩ := h₃ _ (fun k => hc k) z hzc
        exact ⟨m, funext fun I => (hm I).symm⟩
    refine Submodule.FG.of_le (Submodule.FG.sup (Submodule.fg_iSup
      (fun c : Fin c₁ => Submodule.span (MRingOver S ι) (Z c : Set (KH.CechC S ι M 0))) fun c => hZfg c) ?_) hle
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map diag
end KHTheoremS
end GroundTheory.Heights₂.Heights.Kleiman
