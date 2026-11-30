-- Prove2me | solution 1 for BSLambda.CertFamily.dist_eq_two_of_dist_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:26:04.393174+00:00
-- url     : https://prove2.me/submissions/333d7e35-ad82-45e2-be3b-7b678d2045f0

module
public import Definitions.hex_0c.hex_f7.Def_LeanPool_BlockSpectralSensitivity_Spectral_CertFamily
public import Definitions.hex_b4.hex_79.Def_LeanPool_BlockSpectralSensitivity_Spectral_GramClass
public import Theorems.hex_5a.hex_48.Thm_BSLambda_CertFamily_exists_flip_pair_of_dist_eq_one
public import Theorems.hex_ea.hex_44.Thm_BSLambda_CertFamily_ind_eq_false_iff
public import Theorems.hex_a2.hex_e3.Thm_BSLambda_CertFamily_owner_sat
public import Theorems.hex_ef.hex_21.Thm_BSLambda_PartialAssign_Conflict_symm
public import Theorems.hex_1e.hex_42.Thm_BSLambda_PartialAssign_dist_eq_card_violSet
public import Theorems.hex_f8.hex_11.Thm_BSLambda_PartialAssign_dist_eq_zero_iff
public import Theorems.hex_67.hex_af.Thm_BSLambda_PartialAssign_indUnion_eq_false_iff
public import Theorems.hex_0a.hex_ee.Thm_BSLambda_PartialAssign_indUnion_eq_true_iff
public import Theorems.hex_f4.hex_12.Thm_BSLambda_PartialAssign_mem_cube
public import Theorems.hex_64.hex_90.Thm_BSLambda_PartialAssign_mem_fixedSet
public import Theorems.hex_86.hex_71.Thm_BSLambda_PartialAssign_mem_fixedSet_iff_exists
public import Theorems.hex_1d.hex_9f.Thm_BSLambda_PartialAssign_mem_violSet
public import Theorems.hex_de.hex_f1.Thm_BSLambda_PartialAssign_proj_apply
public import Theorems.hex_35.hex_6c.Thm_BSLambda_PartialAssign_proj_eq_of_sat_of_eq_off_fixedSet
public import Theorems.hex_bf.hex_ad.Thm_BSLambda_PartialAssign_proj_sat
public import Theorems.hex_42.hex_71.Thm_BSLambda_PartialAssign_violSet_eq_pair_of_conflict
public import Theorems.hex_06.hex_6c.Thm_BSLambda_card_nbrs
public import Theorems.hex_1f.hex_c5.Thm_BSLambda_flipSet_apply_eq_self_iff
public import Theorems.hex_45.hex_02.Thm_BSLambda_flipSet_apply_of_mem
public import Theorems.hex_29.hex_5b.Thm_BSLambda_flipSet_apply_of_notMem
public import Theorems.hex_b3.hex_d7.Thm_BSLambda_flipSet_empty
public import Theorems.hex_c4.hex_b9.Thm_BSLambda_flipSet_flipSet
public import Theorems.hex_f3.hex_ba.Thm_BSLambda_flipSet_left_inj
public import Theorems.hex_74.hex_ba.Thm_BSLambda_flipSet_zeroInput_apply
public import Theorems.hex_e6.hex_f1.Thm_BSLambda_hammingDist_flipSet
public import Theorems.hex_67.hex_7a.Thm_BSLambda_sum_adj_row
public import Theorems.hex_f1.hex_20.Thm_BSLambda_zeroInput_apply
attribute [local simp] BSLambda.CertFamily.ind_eq_false_iff
attribute [local simp] BSLambda.PartialAssign.dist_eq_zero_iff
attribute [local simp] BSLambda.PartialAssign.indUnion_eq_false_iff
attribute [local simp] BSLambda.PartialAssign.indUnion_eq_true_iff
attribute [local simp] BSLambda.PartialAssign.mem_cube
attribute [local simp] BSLambda.PartialAssign.mem_fixedSet
attribute [local simp] BSLambda.PartialAssign.mem_violSet
attribute [local simp] BSLambda.PartialAssign.proj_apply
attribute [local simp] BSLambda.PartialAssign.proj_sat
attribute [local simp] BSLambda.card_nbrs
attribute [local simp] BSLambda.flipSet_apply_eq_self_iff
attribute [local simp] BSLambda.flipSet_apply_of_mem
attribute [local simp] BSLambda.flipSet_apply_of_notMem
attribute [local simp] BSLambda.flipSet_empty
attribute [local simp] BSLambda.flipSet_flipSet
attribute [local simp] BSLambda.flipSet_left_inj
attribute [local simp] BSLambda.flipSet_zeroInput_apply
attribute [local simp] BSLambda.hammingDist_flipSet
attribute [local simp] BSLambda.sum_adj_row
attribute [local simp] BSLambda.zeroInput_apply



set_option autoImplicit true
@[expose] public section
public section
open BSLambda
variable {V : Type*} [Fintype V] [DecidableEq V]
open BSLambda.CertFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : CertFamily V ι)
namespace BSLambda.CertFamily
theorem _root_.solution {x y : Ones F.ind} (hne : gram F.ind x y ≠ 0)
    (hd : (F.P (F.owner y)).dist x.1 = 1) :
    (F.P (F.owner x)).dist y.1 = 2 ∧ x.1 = (F.P (F.owner x)).proj y.1 := by
  obtain ⟨p, q, hpq, hconf, hyf, hpi, -⟩ := F.exists_flip_pair_of_dist_eq_one hne hd
  have hxs := F.owner_sat x
  have hqi : q ∈ (F.P (F.owner x)).fixedSet :=
    PartialAssign.mem_fixedSet_iff_exists.2 (hconf.imp fun _ hb ↦ hb.1)
  have hviol : (F.P (F.owner x)).violSet y.1 = {p, q} := by
    rw [hyf]
    exact PartialAssign.violSet_eq_pair_of_conflict hxs (hyf ▸ F.owner_sat y) hconf hpi
  refine ⟨by rw [PartialAssign.dist_eq_card_violSet, hviol, Finset.card_pair hpq],
    (PartialAssign.proj_eq_of_sat_of_eq_off_fixedSet hxs fun v hv ↦ ?_).symm⟩
  have hvpq : v ∉ ({p, q} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    exacts [hv hpi, hv hqi]
  rw [hyf, flipSet_apply_of_notMem hvpq]
end BSLambda.CertFamily
