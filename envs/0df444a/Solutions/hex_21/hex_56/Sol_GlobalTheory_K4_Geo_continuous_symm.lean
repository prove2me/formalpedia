-- Prove2me | solution 1 for GlobalTheory.K4.Geo.continuous_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:51.939221+00:00
-- url     : https://prove2.me/submissions/180a66b0-c70f-4a56-99a2-3bcd9da05cf3

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixingSubgroupOfIntermediateFieldProperties
import Theorems.hex_a1.hex_3d.Thm_GlobalTheory_K4_Geo_mem_fixingSubgroup_adjoin_of
import Theorems.hex_ff.hex_a9.Thm_GlobalTheory_KCoh_fam_apply
import Theorems.hex_1b.hex_51.Thm_GlobalTheory_KCoh_ptw_apply
import Theorems.hex_8c.hex_6f.Thm_GlobalTheory_KCoh_pull_apply
import Theorems.hex_c8.hex_06.Thm_GlobalTheory_KCoh_sh_apply
import Theorems.hex_55.hex_ab.Thm_GlobalTheory_KCoh_tw_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KCoh.fam_apply
attribute [local simp] GlobalTheory.KCoh.ptw_apply
attribute [local simp] GlobalTheory.KCoh.pull_apply
attribute [local simp] GlobalTheory.KCoh.sh_apply
attribute [local simp] GlobalTheory.KCoh.tw_apply



set_option autoImplicit false
open GlobalTheory.KCoh Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.Geo
open Topology GlobalTheory.NeedB
variable (F K Ω : Type) [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [Algebra K Ω]
  [IsScalarTower F K Ω]
variable [Algebra.IsAlgebraic F Ω]
namespace GlobalTheory.K4.Geo
theorem _root_.solution : Continuous (equiv F K Ω).symm := by
  apply continuous_of_continuousAt_one (equiv F K Ω).symm
  rw [ContinuousAt, map_one]
  intro U hU
  rw [Filter.mem_map]
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 hU
  obtain ⟨S, hS⟩ : E.FG := IntermediateField.fg_of_fg_toSubalgebra _
    (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 hE))
  have hfd : FiniteDimensional F (IntermediateField.adjoin F (S : Set Ω)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral x)
  refine (mem_nhds_subtype _ _ _).2 ⟨_, (IntermediateField.adjoin F (S : Set Ω)).fixingSubgroup_isOpen.mem_nhds
    (Subgroup.one_mem _), ?_⟩
  intro h hh
  simp only [Set.mem_preimage] at hh ⊢
  apply hEU
  rw [← hS]
  apply mem_fixingSubgroup_adjoin_of
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh x (IntermediateField.subset_adjoin _ _ hx)
end GlobalTheory.K4.Geo
