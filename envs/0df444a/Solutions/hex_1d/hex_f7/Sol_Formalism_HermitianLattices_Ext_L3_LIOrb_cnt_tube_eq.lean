-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.cnt_tube_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:35:15.480475+00:00
-- url     : https://prove2.me/submissions/d9905e58-a202-46dc-9196-1a8157236caa

import Definitions.hex_b9.hex_f8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ApplyMemSmulOfMemAutSub
import Definitions.hex_d1.hex_7b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardQuotInfNeZero
import Definitions.hex_b8.hex_65.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomCongr
import Definitions.hex_25.hex_97.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeVdLeOne
import Definitions.hex_87.hex_bc.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsIntegralAtLocF
import Definitions.hex_02.hex_d0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulTopIff
import Theorems.hex_a2.hex_17.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_DA_apply_mem
import Theorems.hex_bc.hex_97.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_DA_mem_smul_top_iff
import Theorems.hex_85.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_mem_tube_bot
import Theorems.hex_86.hex_5d.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_quot_eq_iff
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_bf.hex_44.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_biUnion
import Theorems.hex_3f.hex_9c.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_gmap
import Theorems.hex_47.hex_d1.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_finite_quot
import Theorems.hex_01.hex_40.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_pow_smul_anti
import Theorems.hex_5c.hex_05.Thm_Formalism_HermitianLattices_Ext_L3_NormResidues_finite_quot
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_c8.hex_2c.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_finite_quot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution {h : V →ₗ⋆[K] V →ₗ[K] K} {A₀ : Submodule (𝓞 K) V}
    (hA₀ : Submodule.IsLattice K A₀) {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) (n : 𝓞 F) {x : V} (hxA : x ∈ locF 𝔭 A₀)
    {J k : ℕ} (hJk : J ≤ k) {D : Subgroup (V ≃ₗ[K] V)} (hD : D ≤ autSub h (locF 𝔭 A₀)) :
    cnt h (locF 𝔭 A₀) 𝔭 k n (tube D (locF 𝔭 A₀) 𝔭 J x) =
      (stabB h (locF 𝔭 A₀) 𝔭 J x).relIndex D * cnt h (locF 𝔭 A₀) 𝔭 k n (tube ⊥ (locF 𝔭 A₀) 𝔭 J x) := by
  classical
  set A := locF 𝔭 A₀ with hA
  have hfinJ : Finite (↥A ⧸ ((extP K 𝔭) ^ J • ⊤ : Submodule (𝓞 K) ↥A)) := finite_quot hA₀ h𝔭 J
  have hfink : Finite (↥A ⧸ ((extP K 𝔭) ^ k • ⊤ : Submodule (𝓞 K) ↥A)) := finite_quot hA₀ h𝔭 k

  let φ : ↥D → ↥A ⧸ ((extP K 𝔭) ^ J • ⊤ : Submodule (𝓞 K) ↥A) := fun g =>
    Submodule.Quotient.mk ⟨(g : V ≃ₗ[K] V) x, DA.apply_mem (hD g.2).2 hxA⟩
  have hφ : ∀ a b : ↥D, φ a = φ b ↔
      (QuotientGroup.mk a : ↥D ⧸ (stabB h A 𝔭 J x).subgroupOf D) = QuotientGroup.mk b := by
    intro a b
    rw [quot_eq_iff hD, eq_comm, Submodule.Quotient.eq, DA.mem_smul_top_iff]
    rfl
  have hfinQ : Finite (↥D ⧸ (stabB h A 𝔭 J x).subgroupOf D) := by
    refine Finite.of_injective (Quotient.lift φ ?_) ?_
    · intro a b hab
      exact (hφ a b).mpr (Quotient.sound hab)
    · intro a b
      induction a using Quotient.inductionOn with | _ a => ?_
      induction b using Quotient.inductionOn with | _ b => ?_
      intro e
      exact (hφ a b).mp e
  have := Fintype.ofFinite (↥D ⧸ (stabB h A 𝔭 J x).subgroupOf D)
  let Ω : (↥D ⧸ (stabB h A 𝔭 J x).subgroupOf D) → Set V := fun c =>
    tube ⊥ A 𝔭 J (((Quotient.out c : ↥D) : V ≃ₗ[K] V) x)
  have hU : tube D A 𝔭 J x = ⋃ c ∈ (Finset.univ : Finset (↥D ⧸ (stabB h A 𝔭 J x).subgroupOf D)), Ω c := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨g, hg, hy⟩
      refine ⟨QuotientGroup.mk (⟨g, hg⟩ : ↥D), ?_⟩
      rw [mem_tube_bot]
      have h1 := (quot_eq_iff (𝔭 := 𝔭) (J := J) (x := x) hD
        (Quotient.out (QuotientGroup.mk (⟨g, hg⟩ : ↥D) : ↥D ⧸ (stabB h A 𝔭 J x).subgroupOf D))
        ⟨g, hg⟩).mp (Quotient.out_eq _)
      have := add_mem hy h1
      rwa [sub_add_sub_cancel] at this
    · rintro ⟨c, hc⟩
      exact ⟨_, (Quotient.out c : ↥D).2, mem_tube_bot.mp hc⟩
  rw [hU, cnt_biUnion h A 𝔭 k n hfink]
  · have hterm : ∀ c, cnt h A 𝔭 k n (Ω c) = cnt h A 𝔭 k n (tube ⊥ A 𝔭 J x) := by
      intro c
      have hg := hD (Quotient.out c : ↥D).2
      have h1 := cnt_gmap hg.1 A 𝔭 k n (tube ⊥ A 𝔭 J x)
      rw [hg.2] at h1
      rw [← h1]
      congr 1
      ext y
      rw [mem_tube_bot]
      constructor
      · intro hy
        refine ⟨((Quotient.out c : ↥D) : V ≃ₗ[K] V)⁻¹ y, ?_, ?_⟩
        · rw [mem_tube_bot]
          have := DA.apply_mem_smul (inv_mem hg).2 _ hy
          rwa [map_sub, ← LinearEquiv.mul_apply, inv_mul_cancel, DA.one_app] at this
        · rw [← LinearEquiv.mul_apply, mul_inv_cancel, DA.one_app]
      · rintro ⟨z, hz, rfl⟩
        rw [← map_sub]
        exact DA.apply_mem_smul hg.2 _ (mem_tube_bot.mp hz)
    rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    rfl
  · intro c _ y hy z hz
    rw [mem_tube_bot] at hy ⊢
    rw [add_sub_right_comm]
    exact add_mem hy (pow_smul_anti 𝔭 A hJk hz)
  · intro c _ c' _ hne
    rw [Set.disjoint_left]
    intro y hy hy'
    apply hne
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    refine (quot_eq_iff (𝔭 := 𝔭) (J := J) (x := x) hD _ _).mpr ?_
    have := sub_mem (mem_tube_bot.mp hy) (mem_tube_bot.mp hy')
    rwa [sub_sub_sub_cancel_left] at this
end Formalism.HermitianLattices.Ext.L3.LIOrb
