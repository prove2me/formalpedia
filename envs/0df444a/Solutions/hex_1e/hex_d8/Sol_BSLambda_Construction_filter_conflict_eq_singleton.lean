-- Prove2me | solution 1 for BSLambda.Construction.filter_conflict_eq_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:41:49.800808+00:00
-- url     : https://prove2.me/submissions/5e44f4a0-9f6d-4fe4-a409-d9214b2b90cc

module
public import Definitions.hex_3a.hex_ec.Def_LeanPool_BlockSpectralSensitivity_Construction_Basic
public import Definitions.hex_29.hex_e4.Def_LeanPool_BlockSpectralSensitivity_Construction_Conflict
public import Theorems.hex_79.hex_7c.Thm_BSLambda_Construction_conflict_gateCoord
public import Theorems.hex_e9.hex_5c.Thm_BSLambda_Construction_eq_gateCoord_of_conflict
public import Theorems.hex_b0.hex_5b.Thm_BSLambda_Construction_card_block
public import Theorems.hex_07.hex_03.Thm_BSLambda_Construction_gateCoord_fst
public import Theorems.hex_76.hex_2f.Thm_BSLambda_Construction_ind_eq_false_iff
public import Theorems.hex_59.hex_76.Thm_BSLambda_Construction_ind_eq_true_iff
public import Theorems.hex_15.hex_62.Thm_BSLambda_Construction_mem_block
public import Theorems.hex_f8.hex_11.Thm_BSLambda_PartialAssign_dist_eq_zero_iff
public import Theorems.hex_67.hex_af.Thm_BSLambda_PartialAssign_indUnion_eq_false_iff
public import Theorems.hex_0a.hex_ee.Thm_BSLambda_PartialAssign_indUnion_eq_true_iff
public import Theorems.hex_f4.hex_12.Thm_BSLambda_PartialAssign_mem_cube
public import Theorems.hex_64.hex_90.Thm_BSLambda_PartialAssign_mem_fixedSet
public import Theorems.hex_1d.hex_9f.Thm_BSLambda_PartialAssign_mem_violSet
public import Theorems.hex_de.hex_f1.Thm_BSLambda_PartialAssign_proj_apply
public import Theorems.hex_bf.hex_ad.Thm_BSLambda_PartialAssign_proj_sat
public import Theorems.hex_1f.hex_c5.Thm_BSLambda_flipSet_apply_eq_self_iff
public import Theorems.hex_45.hex_02.Thm_BSLambda_flipSet_apply_of_mem
public import Theorems.hex_29.hex_5b.Thm_BSLambda_flipSet_apply_of_notMem
public import Theorems.hex_b3.hex_d7.Thm_BSLambda_flipSet_empty
public import Theorems.hex_c4.hex_b9.Thm_BSLambda_flipSet_flipSet
public import Theorems.hex_f3.hex_ba.Thm_BSLambda_flipSet_left_inj
public import Theorems.hex_74.hex_ba.Thm_BSLambda_flipSet_zeroInput_apply
public import Theorems.hex_e6.hex_f1.Thm_BSLambda_hammingDist_flipSet
public import Theorems.hex_c7.hex_14.Thm_BSLambda_mem_commonIn
public import Theorems.hex_9e.hex_94.Thm_BSLambda_mem_commonOut
public import Theorems.hex_a5.hex_ae.Thm_BSLambda_mem_inNbrs
public import Theorems.hex_87.hex_15.Thm_BSLambda_mem_middles
public import Theorems.hex_bc.hex_91.Thm_BSLambda_mem_outNbrs
public import Theorems.hex_f1.hex_20.Thm_BSLambda_zeroInput_apply
attribute [local simp] BSLambda.Construction.card_block
attribute [local simp] BSLambda.Construction.gateCoord_fst
attribute [local simp] BSLambda.Construction.ind_eq_false_iff
attribute [local simp] BSLambda.Construction.ind_eq_true_iff
attribute [local simp] BSLambda.Construction.mem_block
attribute [local simp] BSLambda.PartialAssign.dist_eq_zero_iff
attribute [local simp] BSLambda.PartialAssign.indUnion_eq_false_iff
attribute [local simp] BSLambda.PartialAssign.indUnion_eq_true_iff
attribute [local simp] BSLambda.PartialAssign.mem_cube
attribute [local simp] BSLambda.PartialAssign.mem_fixedSet
attribute [local simp] BSLambda.PartialAssign.mem_violSet
attribute [local simp] BSLambda.PartialAssign.proj_apply
attribute [local simp] BSLambda.PartialAssign.proj_sat
attribute [local simp] BSLambda.flipSet_apply_eq_self_iff
attribute [local simp] BSLambda.flipSet_apply_of_mem
attribute [local simp] BSLambda.flipSet_apply_of_notMem
attribute [local simp] BSLambda.flipSet_empty
attribute [local simp] BSLambda.flipSet_flipSet
attribute [local simp] BSLambda.flipSet_left_inj
attribute [local simp] BSLambda.flipSet_zeroInput_apply
attribute [local simp] BSLambda.hammingDist_flipSet
attribute [local simp] BSLambda.mem_commonIn
attribute [local simp] BSLambda.mem_commonOut
attribute [local simp] BSLambda.mem_inNbrs
attribute [local simp] BSLambda.mem_middles
attribute [local simp] BSLambda.mem_outNbrs
attribute [local simp] BSLambda.zeroInput_apply



set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.Construction
variable {ι : Type*} {r : ℕ}
variable [Fintype ι] [DecidableEq ι] {Arc : ι → ι → Bool} {γ : ι → ι → Fin r} {i j : ι}
namespace BSLambda.Construction
theorem _root_.solution (hT : IsTournament Arc)
    (hji : j ≠ i) (hij : Arc i j) :
    (Finset.univ.filter fun v : Coord ι r ↦ (cert Arc γ i).Conflict (cert Arc γ j) v)
      = {gateCoord γ i j} := by
  ext v
  simp only [Finset.mem_filter_univ, Finset.mem_singleton]
  refine ⟨eq_gateCoord_of_conflict hT hji hij, ?_⟩
  rintro rfl
  exact conflict_gateCoord hji hij
end BSLambda.Construction
