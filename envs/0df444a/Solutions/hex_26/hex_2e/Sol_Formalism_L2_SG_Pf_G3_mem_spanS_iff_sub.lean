-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G3.mem_spanS_iff_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:51:16.9571+00:00
-- url     : https://prove2.me/submissions/811e7086-936c-4f40-b922-268198d0f846

import Definitions.hex_be.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SplitAtOf
import Definitions.hex_09.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemSpanIffSpanS
import Theorems.hex_5a.hex_0e.Thm_Formalism_L2_SG_Pf_G3_form_sum_orth
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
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
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G3
open Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.U0 Formalism.HermitianLattices.Ext.L3.WA
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {S : Subring K} {π : K} {h : V →ₗ⋆[K] V →ₗ[K] K}
namespace Formalism.L2.SG.Pf.G3
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → V}
    (ho : ∀ i j, i ≠ j → h (b i) (b j) = 0) {i₀ : ι} (h0 : h (b i₀) (b i₀) ≠ 0) (T : Subring K)
    (v : V) : (v ∈ spanS T b ∧ h (b i₀) v = 0) ↔
      v ∈ spanS T (fun j : {i // i ≠ i₀} => b j) := by
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hv⟩
    have hci : c i₀ = 0 := by
      rw [form_sum_orth ho c i₀] at hv
      exact (mul_eq_zero.mp hv).resolve_right h0
    refine Exists.intro (fun j => c j) ⟨fun j => hc j, ?_⟩
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀, hci, zero_smul, zero_add]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨Exists.intro (fun i => if hi : i = i₀ then 0 else d ⟨i, hi⟩) ⟨fun i => ?_, ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      exacts [T.zero_mem, hd _]
    · rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
      dsimp only
      rw [dif_pos rfl, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_neg j.2]
    · rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, ho i₀ j (Ne.symm j.2), smul_zero]
end Formalism.L2.SG.Pf.G3
