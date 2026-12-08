-- Prove2me | solution 1 for GlobalTheory.LocMod.Witness.ext_sb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:58:13.069839+00:00
-- url     : https://prove2.me/submissions/2f9cf21f-0b39-445e-8334-96bd8c075113

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Theorems.hex_ab.hex_3b.Thm_GlobalTheory_LocMod_Witness_up_half
import Theorems.hex_a1.hex_93.Thm_GlobalTheory_LocMod_Witness_up_down
import Theorems.hex_82.hex_05.Thm_GlobalTheory_LocMod_Witness_half_add
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_LocMod_Witness_ext_apply
import Theorems.hex_56.hex_65.Thm_GlobalTheory_LocMod_Witness_lat_compact
import Theorems.hex_65.hex_f9.Thm_GlobalTheory_LocMod_Witness_lat_open
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_7c.hex_81.Thm_GlobalTheory_InfAdeleCM_ext_apply
import Theorems.hex_f6.hex_f6.Thm_GlobalTheory_SplitHalf_exists_inv
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_SplitHalf_exists_supp
import Theorems.hex_7f.hex_a2.Thm_GlobalTheory_SplitScalar_half_fin
import Theorems.hex_07.hex_22.Thm_P2M_GlobalTheory_PlaceDatum_exists_nsmul_mem_latO__f2ae63e8ec48


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
open GlobalTheory.LocMod.Witness
open GlobalTheory.SplitHalf
open scoped Topology
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {S T : HSp D}
  (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
include hS hT
namespace GlobalTheory.LocMod.Witness
theorem _root_.solution (Φ) : IsSBHalf p.e (latO S T ΛS ΛT fun _ => True) (ext p FS FT Φ) := by
  classical
  obtain ⟨N, hN, h1⟩ := exists_inv Φ _ (lat_compact p FS FT hS hT)
  obtain ⟨M, hM, h2⟩ := exists_supp Φ.2.2 _ (lat_open p FS FT hS hT) fun x => by
    obtain ⟨n, hn, h⟩ := GlobalTheory.PlaceDatum.exists_nsmul_mem_latO' hS.1 hT.1 _
      (GlobalTheory.SplitScalar.half_fin p.split (up_half p FS FT x))
    exact ⟨n, hn, AddSubgroup.mem_comap.2 (by rw [map_nsmul]; exact h)⟩
  have hne : ∀ t, ext p FS FT Φ t ≠ 0 → IsHalf p.e t ∧ Φ.1 (p.down FS FT t) ≠ 0 := fun t ht => by
    rw [ext_apply] at ht
    split_ifs at ht with h
    · exact ⟨h, ht⟩
    · exact absurd rfl ht
  refine ⟨fun t ht => (hne t ht).1, N * M, Nat.mul_pos hN hM, fun u hu hu' t => ?_, fun t ht => ?_⟩
  · have hh : IsHalf p.e ((N * M) • u) := fun i j => by
      rw [Matrix.smul_apply, nsmul_eq_mul, mul_left_comm, hu' i j]
    rw [ext_apply, ext_apply]
    refine if_congr (half_add hh) ?_ rfl
    have e1 : p.down FS FT ((N * M) • u) = N • (M • p.down FS FT u) := by
      rw [← mul_smul]; exact map_nsmul (downH p FS FT) _ _
    rw [down_add, e1]
    refine h1 _ (nsmul_mem ?_ _) _
    change p.up FS FT (p.down FS FT u) ∈ (latO S T ΛS ΛT fun _ => True)
    rwa [up_down p FS FT hu']
  · have h3 := AddSubgroup.mem_comap.1 (h2 _ (subset_tsupport _ (hne t ht).2))
    rw [map_nsmul] at h3
    change M • p.up FS FT (p.down FS FT t) ∈ _ at h3
    rw [up_down p FS FT (hne t ht).1] at h3
    rw [mul_smul]
    exact nsmul_mem h3 _
end GlobalTheory.LocMod.Witness
