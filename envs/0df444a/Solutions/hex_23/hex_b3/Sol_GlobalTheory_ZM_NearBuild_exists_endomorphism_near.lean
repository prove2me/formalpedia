-- Prove2me | solution 1 for GlobalTheory.ZM.NearBuild.exists_endomorphism_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:59:12.272599+00:00
-- url     : https://prove2.me/submissions/8e162d13-e09a-4dd9-a574-2ab8361694fb

import Mathlib
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseOfDenseP
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsInversionEndomorphismsThetaLevelFamily
import Definitions.hex_d2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomOfGraphsOverRingInvertingElementStatement
import Definitions.hex_0e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GraphInversionEndomorphismCutBoundedDegreeStatement
import Definitions.hex_20.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRepStatement
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEndomorphismsExtendNearGoodPrime
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_75.hex_44.Thm_GlobalTheory_T_exists_familyHom_of_graphs_over_ring_inverting_element
import Theorems.hex_e7.hex_bf.Thm_GlobalTheory_T_graph_inversion_endomorphism_cut_bounded_degree
import Theorems.hex_a4.hex_d9.Thm_GlobalTheory_T_isProj_proper_relAmple_of_projectiveCoordinateRep
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_ZM_EndBuild_cut_fibre
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_42.hex_b1.Thm_GlobalTheory_ZM_NearBuild_mem_objPrimes
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZM.NearBuild
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.NearBuild
open GlobalTheory.ZM.EndBuild
namespace GlobalTheory.ZM.NearBuild
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (g : ℕ) (J : Type) [Finite J] (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ n : ℕ), n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)) (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] (β : o →+* R) (v : Ix g ((n ^ j) ^ 2) → R) (Z : Over (Sp R)) (M : LB Z.left) (th : Ix g ((n ^ j) ^ 2) → M.Sec) (sc : Ix g ((n ^ j) ^ 2) → (Out.baseOver (Sp R) ⟶ Z)) (q₀ : Ideal R) (i : Option J), Den b Mat κ β v q₀ → Fam b Mat κ β v (n ^ 2) M th sc → Smooth Z.hom → ∃ f : R, f ∉ q₀ ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), IsUnit (ρ f) → ∀ (Z' : Over (Sp R')) (π : Z'.left ⟶ Z.left), IsPullback π Z'.hom Z.hom (spMap ρ) → ∃ F : Z' ⟶ Z', EndOk b Mat κ β v (n ^ 2) M th sc ρ π i F := by
  intro hL hL2 g J _ Mat κ n hn hodd
  obtain ⟨j₀, hj₀⟩ := GlobalTheory.T.graph_inversion_endomorphism_cut_bounded_degree hL hL2 g J Mat κ n hn hodd
  refine ⟨j₀, fun j hj o _ b R _ _ _ β v Z M th sc q₀ i hden hfam hsm => ?_⟩
  have : NeZero ((n ^ j) ^ 2) := ⟨pow_ne_zero _ (pow_ne_zero _ hn.ne_zero)⟩
  obtain ⟨⟨I, p, hrep, hp⟩, -, hfib⟩ := hfam
  have hprop := (GlobalTheory.T.isProj_proper_relAmple_of_projectiveCoordinateRep R _ I Z M th hrep).2.1
  obtain ⟨Q, d, hQ⟩ := hj₀ j hj o b i
  let G : ∀ (K : Type) [Field K] (x : R →+* K), (pullback Z.hom (spMap x) ⟶ Z.left) → Prop := fun K _ x f =>
    ∃ (_ : IsAlgClosed K) (s : Sp K ⟶ Sp o) (t : TObj g ((n ^ j) ^ 2) J b s) (φ : t.A.left ⟶ Z.left)
      (hφ : Fib (n ^ 2) M th sc x t φ), Good b Mat κ β v x t ∧
      f = hφ.1.isoPullback.inv ≫ (i.elim (𝟙 t.A)⁻¹ t.act : t.A ⟶ t.A).left ≫ φ
  have hG : ∀ q ∈ objPrimes b Mat κ β v,
      ∃ (K : Type) (_ : Field K) (x : R →+* K) (φ : _), RingHom.ker x = q ∧ G K x φ := by
    intro q hq
    obtain ⟨K, _, _, x, s, t, hx, ht⟩ := mem_objPrimes.1 hq
    obtain ⟨φ, hφ⟩ := hfib K x s t ht
    exact ⟨K, inferInstance, x, _, hx, inferInstance, s, t, φ, hφ, ht, rfl⟩
  obtain ⟨K₀, _, x₀, φ₀, hx₀, hG₀⟩ := hG q₀ hden.2
  obtain ⟨f, hf, H⟩ := GlobalTheory.T.exists_familyHom_of_graphs_over_ring_inverting_element R _ _ (Ix g ((n ^ j) ^ 2)) Z Z I I M M th th p (fun h => p (labMap _ Mat i h)) Q d G
    hrep hrep hprop hprop hsm (by
      rintro K _ x f ⟨_, s, t, φ, ⟨hφ, ⟨σ, hE, hσ⟩, hb, hl⟩, ⟨hs, ht, -⟩, rfl⟩
      refine ⟨?_, cut_fibre (m := n ^ 2) i Q d t ht σ ?_ Z M hrep.1 th sc p hp x φ hφ hσ hl⟩
      · rw [Category.assoc, Category.assoc, hφ.w, ← Category.assoc (Option.elim _ _ _ : t.A ⟶ t.A).left, Over.w,
          ← Category.assoc, IsPullback.isoPullback_inv_snd]
      · rw [← spMap_comp] at hs
        subst hs
        exact fun p' q' f hf h => hQ K (x.comp β) t σ p' q' f ht hf hE h)
    (fun r hr => hden.1 r fun q hq hqp => hr q (hG q hq) hqp) K₀ x₀ φ₀ hG₀
  refine ⟨f, fun h => hf (by rw [← hx₀] at h; exact h), fun R' _ ρ hu Z' π hpb => ?_⟩
  obtain ⟨F₀, hF₀, hF⟩ := H R' ρ hu Z'.left π Z'.hom hpb.w
  refine ⟨Over.homMk (hpb.lift F₀ Z'.hom hF₀) (hpb.lift_snd _ _ _), ?_⟩
  intro K _ _ x s t φ ht hφ hw
  have e := hF K (x.comp ρ) _ ⟨inferInstance, s, t, φ ≫ π, hφ, ht, rfl⟩ (hφ.1.isoPullback.inv ≫ φ)
    (by rw [Category.assoc, IsPullback.isoPullback_inv_fst])
  rw [Category.assoc, cancel_epi] at e
  refine hpb.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, e]
    exact congrArg (φ ≫ ·) (hpb.lift_fst _ _ _)
  · rw [Category.assoc, Category.assoc, Over.w, hw, ← Category.assoc, Over.w]
end GlobalTheory.ZM.NearBuild
