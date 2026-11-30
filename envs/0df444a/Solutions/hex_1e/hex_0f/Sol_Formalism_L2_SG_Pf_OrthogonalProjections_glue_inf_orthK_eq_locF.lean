-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrthogonalProjections.glue_inf_orthK_eq_locF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:11:16.357382+00:00
-- url     : https://prove2.me/submissions/ef3a969a-3f5d-4224-85fc-470e58de4797

import Mathlib
import Definitions.hex_8e.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormMemOfDual
import Definitions.hex_5f.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DualLeGlue
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_45.hex_47.Thm_Formalism_L2_SG_Pf_G6_prO_add
import Theorems.hex_e5.hex_29.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_orth_projection_of_mem_compl
import Theorems.hex_83.hex_e5.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_orth_projection_symm_of_mem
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
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrthogonalProjections
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G6
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {U : Submodule K V} {hc : IsCompl U (orthK h U)}
  {M T Λ Λ₀ : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}
  {P : Module.End (𝓞 K) (DiscMod h (orthK h U) T 𝔭)}
namespace Formalism.L2.SG.Pf.OrthogonalProjections
theorem _root_.solution (hG₀ : Good hc M T 𝔭 Λ₀) :
    glue hc T 𝔭 Λ₀ P ⊓ (orthK h U).restrictScalars (𝓞 K) = locF 𝔭 T := by
  ext x
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨⟨b, hb, y, hy, c, hcy, hU, hP⟩, hxW⟩
    have hx0 : prO hc x = 0 := orth_projection_of_mem_compl (hc' := hc) hxW
    have hxb : (b : V) = x := by rw [hb, orth_projection_symm_of_mem (hc' := hc) hxW]
    have hyc : (c : V) = y := by
      rw [hcy]
      have e := prO_add hc y
      rw [hU, hx0, zero_add] at e
      exact e
    have hyW : y ∈ orthK h U := by
      rw [← hyc, hcy]
      first
      | exact Submodule.projection_apply_mem _ _ _ _
      | exact Submodule.projection_apply_mem _ _ _
      | exact Submodule.projection_apply_mem _ _
      | (unfold prO; simp)
    have hyT : y ∈ locF 𝔭 T := by
      rw [← hG₀.cW]
      exact Submodule.mem_inf.2 ⟨hy, hyW⟩
    have hc0 : (Submodule.Quotient.mk c : DiscMod h (orthK h U) T 𝔭) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_comap.2 (by rw [Submodule.subtype_apply, hyc]; exact hyT))
    rw [hc0, map_zero] at hP
    have hb' := Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 hP)
    rw [Submodule.subtype_apply, hxb] at hb'
    exact hb'
  · intro hx
    have hxΛW : x ∈ Λ₀ ⊓ (orthK h U).restrictScalars (𝓞 K) := by
      rw [hG₀.cW]
      exact hx
    obtain ⟨hxΛ, hxW⟩ := Submodule.mem_inf.1 hxΛW
    have hxW' : x ∈ orthK h U := hxW
    have hps : prO hc.symm x = x := orth_projection_symm_of_mem (hc' := hc) hxW'
    have hmem : prO hc.symm x ∈ locF 𝔭 (dualIn h (orthK h U) T) := hG₀.iW x hxΛ
    refine ⟨⟨⟨prO hc.symm x, hmem⟩, rfl, x, hxΛ, ⟨prO hc.symm x, hmem⟩, rfl, rfl, ?_⟩, hxW'⟩
    have hc0 : (Submodule.Quotient.mk (⟨prO hc.symm x, hmem⟩ : ↥(locF 𝔭 (dualIn h (orthK h U) T))) :
        DiscMod h (orthK h U) T 𝔭) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_comap.2 (by rw [hps] at hmem ⊢; exact hx : prO hc.symm x ∈ locF 𝔭 T))
    rw [hc0, map_zero]
end Formalism.L2.SG.Pf.OrthogonalProjections
