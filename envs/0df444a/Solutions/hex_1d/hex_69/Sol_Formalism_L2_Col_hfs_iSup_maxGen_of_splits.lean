-- Prove2me | solution 1 for Formalism.L2.Col.hfs_iSup_maxGen_of_splits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:10.041791+00:00
-- url     : https://prove2.me/submissions/fbde49a8-5981-4eb2-89f0-bb8c2bcab746

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Theorems.hex_1f.hex_8c.Thm_Formalism_L2_Col_hfs_aeval_restrict
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d8.hex_07.Thm_UpperTheory_Reformulated_B_Qh20_hfs_aeval_restrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional L W] (f : Module.End L W) (hs : (minpoly L f).Splits) :
    ⨆ μ, f.maxGenEigenspace μ = ⊤ := by
  suffices H : ∀ n, ∀ (W : Type) [AddCommGroup W] [Module L W] [FiniteDimensional L W] (f : Module.End L W),
      (minpoly L f).Splits → finrank L W = n → ⨆ μ, f.maxGenEigenspace μ = ⊤ from H _ W f hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro W _ _ _ f hs h_dim
  rcases n with - | n
  · rw [← top_le_iff]
    simp only [Submodule.finrank_eq_zero.1 (Eq.trans (finrank_top _ _) h_dim), bot_le]
  · have : Nontrivial W := finrank_pos_iff.1 (by rw [h_dim]; exact Nat.zero_lt_succ _)
    have hint : IsIntegral L f := Algebra.IsIntegral.isIntegral f
    obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, f.HasEigenvalue μ₀ := by
      have hd : (minpoly L f).degree ≠ 0 := by
        rw [degree_eq_natDegree (minpoly.ne_zero hint)]
        exact_mod_cast (minpoly.natDegree_pos hint).ne'
      obtain ⟨μ, hμ⟩ := hs.exists_eval_eq_zero hd
      exact ⟨μ, Module.End.hasEigenvalue_of_isRoot hμ⟩
    let ES := f.genEigenspace μ₀ (finrank L W)
    let ER := f.genEigenrange μ₀ (finrank L W)
    have h_f_ER : ∀ x : W, x ∈ ER → f x ∈ ER := fun x hx =>
      map_genEigenrange_le (Submodule.mem_map_of_mem hx)
    let f' : Module.End L ER := f.restrict h_f_ER
    have hs' : (minpoly L f').Splits := by
      refine hs.of_dvd (minpoly.ne_zero hint) (minpoly.dvd L f' ?_)
      ext x
      rw [hfs_aeval_restrict f h_f_ER, minpoly.aeval]
      rfl
    have h_dim_ES_pos : 0 < finrank L ES := by
      dsimp +instances only [ES]
      rw [h_dim]
      apply pos_finrank_genEigenspace_of_hasEigenvalue hμ₀ (Nat.zero_lt_succ n)
    have h_dim_add : finrank L ER + finrank L ES = finrank L W := by
      dsimp +instances only [ER, ES]
      rw [Module.End.genEigenspace_nat, Module.End.genEigenrange_nat]
      apply LinearMap.finrank_range_add_finrank_ker
    have h_dim_ER : finrank L ER < n.succ := by omega
    have ih_ER : ⨆ (μ : L), f'.maxGenEigenspace μ = ⊤ := ih (finrank L ER) h_dim_ER ER f' hs' rfl
    have ih_ER' : ⨆ (μ : L), (f'.maxGenEigenspace μ).map ER.subtype = ER := by
      simp only [(Submodule.map_iSup _ _).symm, ih_ER, Submodule.map_subtype_top ER]
    have hff' : ∀ μ, (f'.maxGenEigenspace μ).map ER.subtype ≤ f.maxGenEigenspace μ := by
      intros
      rw [maxGenEigenspace, genEigenspace_restrict]
      apply Submodule.map_comap_le
    have hER : ER ≤ ⨆ (μ : L), f.maxGenEigenspace μ := by
      rw [← ih_ER']
      exact iSup_mono hff'
    have hES : ES ≤ ⨆ (μ : L), f.maxGenEigenspace μ :=
      ((f.genEigenspace μ₀).mono le_top).trans (le_iSup f.maxGenEigenspace μ₀)
    have h_disjoint : Disjoint ER ES := generalized_eigenvec_disjoint_range_ker f μ₀
    change ⨆ (μ : L), f.maxGenEigenspace μ = ⊤
    rw [← top_le_iff, ← Submodule.eq_top_of_disjoint ER ES h_dim_add.ge h_disjoint]
    apply sup_le hER hES
end Formalism.L2.Col
