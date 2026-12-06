-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.cone_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:47:00.276987+00:00
-- url     : https://prove2.me/submissions/7ee4d6ee-4e1f-4a0f-b3e5-faa49b04f7b0

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_2c.hex_e7.Thm_GlobalTheory_CompanionTheory_QredFlat_B_shD
import Theorems.hex_99.hex_ff.Thm_GlobalTheory_CompanionTheory_QredFlat_shD_B
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
namespace GlobalTheory.CompanionTheory.QredFlat
theorem _root_.solution {K L : Cx.{1} W} (f : Cx.Hom K L (RingHom.id W))
    (hb : ∀ j, Function.Bijective (f.mapH j)) (n : ℕ) (x : (cone f).X n) (hx : (cone f).d n x = 0) :
    x ∈ (cone f).B n := by
  obtain ⟨x1, x2⟩ := x
  have h1 : K.d n x1 = 0 := congrArg Prod.fst hx
  have h2 : gf f n x1 - shD L n x2 = 0 := congrArg Prod.snd hx
  have h2' : f.f n x1 = sdL L n x2 := sub_eq_zero.1 h2
  have h3 : f.mapH n (K.cls x1 h1) = 0 := (Submodule.Quotient.mk_eq_zero ((L.B n).submoduleOf (L.Z n))).2 (by
    change f.f n x1 ∈ L.B n
    rw [h2']
    exact shD_B L n x2)
  have h4 : x1 ∈ K.B n :=
    (Submodule.Quotient.mk_eq_zero ((K.B n).submoduleOf (K.Z n))).1
      ((injective_iff_map_eq_zero _).1 (hb n).1 _ h3)
  cases n with
  | zero =>
    have h5 : x1 = 0 := h4
    exact Prod.ext h5 rfl
  | succ n =>
    change L.X n at x2
    obtain ⟨w, hw⟩ := h4
    have hw' : K.d n w = x1 := hw
    have h2'' : f.f (n + 1) x1 = L.d n x2 := h2'
    have h5 : L.d n (x2 - f.f n w) = 0 := by
      rw [map_sub, f.comm, hw', h2'', sub_self]
    obtain ⟨c, hc⟩ := (hb n).2 (L.cls _ h5)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have h6 : f.f n z.1 - (x2 - f.f n w) ∈ L.B n :=
      (Submodule.Quotient.eq ((L.B n).submoduleOf (L.Z n))).1 hc
    obtain ⟨t, ht⟩ := B_shD L n _ h6
    refine ⟨(w + z.1, t), Prod.ext ?_ ?_⟩
    · change K.d n (w + z.1) = x1
      rw [map_add, hw', LinearMap.mem_ker.1 z.2, add_zero]
    · change f.f n (w + z.1) - sdL L n t = x2
      rw [ht, map_add]
      abel
end GlobalTheory.CompanionTheory.QredFlat
