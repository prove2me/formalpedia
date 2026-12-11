-- Prove2me | solution 1 for TaoFinitaryISP.isp0_iff_isp1
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:18:08.530309+00:00
-- url     : https://prove2.me/submissions/461d4272-52dc-46ba-945a-d79ac2c63766

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_isp0_iff_isp1


end TaoAux_isp0_iff_isp1

open TaoAux_isp0_iff_isp1

theorem solution : ISP0 ↔ ISP1 := by
  constructor
  · intro h H _ _ _ hH T
    obtain ⟨V, hVc, hVbot, hVtop, hVinv⟩ := h H hH T
    obtain ⟨v0, hv0V, hv0⟩ := (Submodule.ne_bot_iff V).mp hVbot
    have hperp : Vᗮ ≠ ⊥ := by
      intro hp
      haveI : CompleteSpace V := hVc.completeSpace_coe
      exact hVtop (Submodule.orthogonal_eq_bot_iff.mp hp)
    obtain ⟨w0, hw0V, hw0⟩ := (Submodule.ne_bot_iff Vᗮ).mp hperp
    refine ⟨((‖v0‖ : ℂ))⁻¹ • v0, ((‖w0‖ : ℂ))⁻¹ • w0, norm_smul_inv_norm hv0,
      norm_smul_inv_norm hw0, ?_⟩
    intro n
    have hTn : ∀ n : ℕ, ∀ x ∈ V, (T ^ n) x ∈ V := by
      intro n
      induction n with
      | zero =>
        intro x hx
        simpa using hx
      | succ k ih =>
        intro x hx
        rw [pow_succ]
        exact ih _ (hVinv x hx)
    have h1 : (T ^ n) (((‖v0‖ : ℂ))⁻¹ • v0) ∈ V := hTn n _ (V.smul_mem _ hv0V)
    exact (Submodule.mem_orthogonal V _).mp (Vᗮ.smul_mem _ hw0V) _ h1
  · intro h H _ _ _ hH T
    obtain ⟨v, w, hv, hw, horth⟩ := h H hH T
    have hTS : ∀ y ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v),
        T y ∈ Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        exact Submodule.subset_span ⟨n + 1, by simp [pow_succ']⟩
      | zero => simp
      | add a b _ _ ha hb =>
        rw [map_add]
        exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        rw [map_smul]
        exact Submodule.smul_mem _ c ha
    have hwperp : w ∈ (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        exact horth n
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    refine ⟨(Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v)).topologicalClosure,
      Submodule.isClosed_topologicalClosure _, ?_, ?_, ?_⟩
    · intro hbot
      have hvS : v ∈ (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
      rw [hbot, Submodule.mem_bot] at hvS
      rw [hvS, norm_zero] at hv
      exact zero_ne_one hv
    · intro htop
      have hwS : w ∈ (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v)).topologicalClosure :=
        htop ▸ Submodule.mem_top
      have hw2 : w ∈ ((Submodule.span ℂ
          (Set.range fun n : ℕ => (T ^ n) v)).topologicalClosure)ᗮ := by
        rw [Submodule.orthogonal_closure]
        exact hwperp
      have h0 : ⟪w, w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hw2 w hwS
      rw [inner_self_eq_zero] at h0
      rw [h0, norm_zero] at hw
      exact zero_ne_one hw
    · intro x hx
      have hmaps : Set.MapsTo T
          ((Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v) : Submodule ℂ H) : Set H)
          ((Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v) : Submodule ℂ H) : Set H) :=
        hTS
      exact (hmaps.closure T.continuous) hx
