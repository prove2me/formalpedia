-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G3.mem_cutW_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:10:33.223579+00:00
-- url     : https://prove2.me/submissions/4b249b1c-5ef3-43be-9156-57fcf8faff62

import Definitions.hex_09.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemSpanIffSpanS
import Definitions.hex_be.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SplitAtOf
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Module
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G3
open Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.U0 Formalism.HermitianLattices.Ext.L3.WA

section
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K}
theorem aux_coef {ι : Type} [Fintype ι] {b : ι → V} (ho : ∀ i j, i ≠ j → h (b i) (b j) = 0) (i₀ : ι) (c : ι → K) :
    h (b i₀) (∑ i, c i • b i) = c i₀ * h (b i₀) (b i₀) := by
  rw [map_sum, Finset.sum_eq_single i₀]
  · rw [map_smul, smul_eq_mul]
  · intro i _ hi
    rw [map_smul, ho _ _ (Ne.symm hi), smul_zero]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem aux_split {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → V) (i₀ : ι) (c : ι → K) (hc : c i₀ = 0) :
    ∑ i, c i • b i = ∑ j : {i // i ≠ i₀}, c j • b j := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => c i • b i) i₀, hc, zero_smul, zero_add]

theorem aux_ext {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → V) (i₀ : ι) (d : {i // i ≠ i₀} → K) :
    ∑ j : {i // i ≠ i₀}, d j • b j = ∑ i, (if hi : i ≠ i₀ then d ⟨i, hi⟩ else 0) • b i := by
  rw [aux_split b i₀ (fun i => if hi : i ≠ i₀ then d ⟨i, hi⟩ else 0) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos j.2]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G3
open Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.U0 Formalism.HermitianLattices.Ext.L3.WA
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {S : Subring K} {π : K} {h : V →ₗ⋆[K] V →ₗ[K] K}
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → V}
    (ho : ∀ i j, i ≠ j → h (b i) (b j) = 0) {i₀ : ι} (h0 : h (b i₀) (b i₀) ≠ 0) (v : V) :
    v ∈ cutW h (Submodule.span K (Set.range b)) (b i₀) ↔
      v ∈ Submodule.span K (Set.range (fun j : {i // i ≠ i₀} => b j))  := by
  constructor
  · intro hv
    obtain ⟨hs, hk⟩ := Submodule.mem_inf.mp hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hs
    have hk' : h (b i₀) (∑ i, c i • b i) = 0 := hk
    rw [aux_coef ho] at hk'
    have c0 : c i₀ = 0 := (mul_eq_zero.mp hk').resolve_right h0
    exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun j => c j, (aux_split b i₀ c c0).symm⟩
  · intro hv
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
    rw [aux_ext b i₀ d]
    refine Submodule.mem_inf.mpr ⟨(Submodule.mem_span_range_iff_exists_fun K).mpr ⟨_, rfl⟩, ?_⟩
    show h (b i₀) _ = 0
    rw [aux_coef ho, dif_neg (by simp), zero_mul]

