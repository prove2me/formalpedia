-- Prove2me | solution 1 for GroundTheory.GroupCoh.tateTheoremIso_zero_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:39:02.096647+00:00
-- url     : https://prove2.me/submissions/72643193-90c9-4c8e-82f7-311f1f76c110

import Mathlib
import Definitions.hex_d2.hex_36.Def_GroundTheory_TateCohomology_SplittingCohTrivial
import Definitions.hex_00.hex_20.Def_GroundTheory_TateCohomology_TateDeltaZero
import Definitions.hex_cc.hex_a6.Def_GroundTheory_TateCohomology_TateSubgroupMaps
import Definitions.hex_e5.hex_9d.Def_GroundTheory_TateCohomology_TateTheorem
import Theorems.hex_56.hex_72.Thm_GroundTheory_GroupCoh_exists_tateComplex_cycles_zero
import Theorems.hex_d3.hex_e0.Thm_GroundTheory_GroupCoh_tateCohomologyZeroIso_inv_mk
import Theorems.hex_04.hex_29.Thm_P2M_GroundTheory_GroupCoh____augTrivSES_res_ac40718a115e
import Theorems.hex_c4.hex_df.Thm_P2M_GroundTheory_GroupCoh___splittingSES_res____76acf067f5e4
import Theorems.hex_c3.hex_64.Thm_P2M_GroundTheory_GroupCoh_t__comp_tateIsoH_ed31795245a8
import Theorems.hex_07.hex_1f.Thm_P2M_GroundTheory_GroupCoh_tateIsoH___zero_apply_fafde24824b4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory Limits Rep
open GroundTheory GroundTheory.GroupCoh
variable {G : Type} [Group G] [Fintype G] (M : Rep ℤ G) (u : groupCohomology M 2)
  (h1 : ∀ S : Subgroup G, IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup G,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup G) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
include h1 h2 h3
variable (S : Subgroup G) [Fintype S]
namespace GroundTheory.GroupCoh
theorem _root_.solution :
    (tateIsoH (res S.subtype M) (0 + 2) 2 (by norm_num)).hom.hom
      ((tateTheoremIso M u h1 h2 h3 S 0).hom.hom (tateOneClass S)) =
      groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u := by
  obtain ⟨c, hc⟩ := exists_tateComplex_cycles_zero (Rep.trivial ℤ S ℤ) ⟨(1 : ℤ), fun _ => rfl⟩
  have hcls : tateOneClass S = ((tateComplex (Rep.trivial ℤ S ℤ)).homologyπ 0).hom c :=
    tateCohomologyZeroIso_inv_mk _ c _ hc.symm
  have hx : ((augTrivSES ℤ G).map (resFunctor S.subtype)).f.hom ∘
      (fun s : S => augIdealSubOne (k := ℤ) (s : G)) =
      groupCohomology.d₀₁ ((augTrivSES ℤ G).map (resFunctor S.subtype)).X₂
        (MonoidAlgebra.single (1 : G) (1 : ℤ)) := by
    funext h
    change MonoidAlgebra.single (h : G) (1 : ℤ) - MonoidAlgebra.single 1 1 =
      (Rep.leftRegular ℤ G).ρ (h : G) (MonoidAlgebra.single 1 1) - MonoidAlgebra.single 1 1
    rw [Representation.ofMulAction_single, smul_eq_mul, mul_one]
  have ha := tateIsoH_δ_zero_apply (augTrivSES_res_shortExact ℤ S.subtype)
    (oneInvariant ℤ S.subtype) (MonoidAlgebra.single (1 : G) (1 : ℤ))
    (by exact augmentation_single (k := ℤ) (1 : G) (1 : ℤ)) _ hx c hc
  have hcoc : (⟨fun s : S => augIdealSubOne (k := ℤ) (s : G),
      groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ (augTrivSES_res_shortExact ℤ S.subtype) hx⟩ :
        groupCohomology.cocycles₁ (res S.subtype (augIdeal ℤ G))) = augCocycle ℤ S.subtype := rfl
  have hs : (tateIsoH ((splittingSES M u).map (resFunctor S.subtype)).X₁ ((1 : ℕ) + 1) (1 + 1)
      (Nat.cast_succ 1).symm).hom.hom
      ((tδ ((shortExact_res S.subtype).2 (splittingSES_shortExact M u)) (1 : ℕ) ((1 : ℕ) + 1)
        rfl).hom ((TateCohomology.δ (augTrivSES_res_shortExact ℤ S.subtype) 0).hom
          (((tateComplex (Rep.trivial ℤ S ℤ)).homologyπ 0).hom c))) =
      (groupCohomology.δ ((shortExact_res S.subtype).2 (splittingSES_shortExact M u)) 1 (1 + 1)
        rfl).hom ((tateIsoH ((splittingSES M u).map (resFunctor S.subtype)).X₃ (1 : ℕ) 1
          rfl).hom.hom ((TateCohomology.δ (augTrivSES_res_shortExact ℤ S.subtype) 0).hom
            (((tateComplex (Rep.trivial ℤ S ℤ)).homologyπ 0).hom c))) :=
    congr(($(tδ_comp_tateIsoH ((shortExact_res S.subtype).2
      (splittingSES_shortExact M u)) 1)).hom
        ((TateCohomology.δ (augTrivSES_res_shortExact ℤ S.subtype) 0).hom
          (((tateComplex (Rep.trivial ℤ S ℤ)).homologyπ 0).hom c)))
  have key := δ_splittingSES_res_δ₀ M u S.subtype
  rw [δ₀_augTrivSES_res] at key
  rw [hcls]
  refine hs.trans ?_
  refine Eq.trans ?_ key
  exact congrArg (groupCohomology.δ ((shortExact_res S.subtype).2
    (splittingSES_shortExact M u)) 1 2 rfl).hom (ha.trans (congrArg _ hcoc))
end GroundTheory.GroupCoh
