-- Prove2me | Definitions.hex_84.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CechLevelIsoSigmaIntersectionsOfCoprod
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CechLevelIsoSigmaIntersectionsOfCoprod
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T16:03:10.937974+00:00
-- url     : https://prove2.me/theorems/84ce2898-62d3-58d0-ad84-5c0956d2482f
-- title:
--   Cech Level Iso Sigma Intersections Of Coprod
-- statement:
--   Definitions and structural lemmas for Cech Level Iso Sigma Intersections Of Coprod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/CechLevelIsoSigmaIntersectionsOfCoprod.lean

import Mathlib
import Definitions.hex_bd.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_CechYoneda
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace UpperTheory.Cb.RestrictionCovers
open LateralTheory.E.CechSigmaProof LateralTheory.E.CechSigma_xy1Pf_Lev
theorem mem_iInf_fin {T : Type*} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → TopologicalSpace.Opens T) (x : T) : x ∈ ⨅ k, U k ↔ ∀ k, x ∈ U k := by
  refine ⟨fun h k => (iInf_le U k) h, fun h => ?_⟩
  rw [← Finset.inf_univ_eq_iInf, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
  simp [Finset.inf_eq_iInf, h]
section
variable {X : Scheme.{0}} (O : X.Opens) {ι : Type} (V : ι → X.Opens) (hV : ∀ j, V j ≤ O) {n : ℕ}
abbrev P (n : ℕ) : Scheme.{0} :=
  widePullback O.toScheme (fun _ : Fin (n + 1) => ∐ fun j => (V j).toScheme) (fun _ => cov O V hV)
theorem ι_cov (i : ι) : Sigma.ι (fun j => (V j).toScheme) i ≫ cov O V hV ≫ O.ι = (V i).ι := by
  simp [cov]
variable (W : (Fin (n + 1) → ι) → X.Opens) (hW : ∀ j x, x ∈ W j ↔ ∀ k, x ∈ V (j k))
include hW in
theorem le_V (j) (k) : W j ≤ V (j k) := fun x hx => (hW j x).1 hx k
include hV hW in
theorem le_O (j) : W j ≤ O := (le_V V W hW j 0).trans (hV _)
def cmp (j : Fin (n + 1) → ι) : (W j).toScheme ⟶ P O V hV n :=
  WidePullback.lift (X.homOfLE (le_O O V hV W hW j))
    (fun k => X.homOfLE (le_V V W hW j k) ≫ Sigma.ι (fun j => (V j).toScheme) (j k))
    (fun k => by
      rw [← cancel_mono O.ι]
      simp [cov])
theorem cmp_base (j) : cmp O V hV W hW j ≫ WidePullback.base _ = X.homOfLE (le_O O V hV W hW j) :=
  WidePullback.lift_base ..
theorem cmp_π (j) (k) : cmp O V hV W hW j ≫ WidePullback.π _ k =
    X.homOfLE (le_V V W hW j k) ≫ Sigma.ι (fun j => (V j).toScheme) (j k) :=
  WidePullback.lift_π ..
def PJ (j : Fin (n + 1) → ι) : (P O V hV n).Opens :=
  ⨅ k, (WidePullback.π (fun _ : Fin (n + 1) => cov O V hV) k) ⁻¹ᵁ
    (Sigma.ι (fun j => (V j).toScheme) (j k)).opensRange
theorem mem_PJ (j) (x : P O V hV n) : x ∈ PJ O V hV j ↔
    ∀ k, ∃ z, Sigma.ι (fun j => (V j).toScheme) (j k) z =
      WidePullback.π (fun _ : Fin (n + 1) => cov O V hV) k x := by
  rw [PJ, mem_iInf_fin]
  rfl
include hW in
theorem hr (j) : Set.range ((PJ O V hV j).ι ≫
    WidePullback.base (fun _ : Fin (n + 1) => cov O V hV) ≫ O.ι) ⊆ Set.range (W j).ι := by
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι]
  refine (hW j _).2 fun k => ?_
  obtain ⟨z, hz⟩ := (mem_PJ O V hV j _).1 y.2 k
  have e : (V (j k)).ι z = ((PJ O V hV j).ι ≫
      WidePullback.base (fun _ : Fin (n + 1) => cov O V hV) ≫ O.ι) y := by
    rw [← ι_cov O V hV (j k), Scheme.Hom.comp_apply, hz, ← WidePullback.π_arrow _ k]
    simp only [Scheme.Hom.comp_apply, Category.assoc]
    rfl
  rw [← e]
  exact (V (j k)).ι_apply z ▸ z.2
def rr (j : Fin (n + 1) → ι) : (PJ O V hV j).toScheme ⟶ (W j).toScheme :=
  IsOpenImmersion.lift (W j).ι _ (hr O V hV W hW j)
theorem rr_ι (j) : rr O V hV W hW j ≫ (W j).ι =
    (PJ O V hV j).ι ≫ WidePullback.base (fun _ : Fin (n + 1) => cov O V hV) ≫ O.ι :=
  IsOpenImmersion.lift_fac _ _ _
theorem rr_cmp (j) : rr O V hV W hW j ≫ cmp O V hV W hW j = (PJ O V hV j).ι := by
  apply WidePullback.hom_ext
  · intro k
    have hs : Set.range ((PJ O V hV j).ι ≫ WidePullback.π (fun _ : Fin (n + 1) => cov O V hV) k) ⊆
        Set.range (Sigma.ι (fun j => (V j).toScheme) (j k)) := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := (mem_PJ O V hV j _).1 y.2 k
      exact ⟨z, by rw [hz, Scheme.Hom.comp_apply]; rfl⟩
    rw [Category.assoc, cmp_π, ← IsOpenImmersion.lift_fac _ _ hs, ← Category.assoc]
    congr 1
    rw [← cancel_mono (V (j k)).ι, Category.assoc, Scheme.homOfLE_ι, rr_ι, ← ι_cov O V hV (j k),
      IsOpenImmersion.lift_fac_assoc, Category.assoc, WidePullback.π_arrow_assoc]
  · rw [Category.assoc, cmp_base, ← cancel_mono O.ι, Category.assoc, Scheme.homOfLE_ι, rr_ι,
      Category.assoc]
theorem hr3 (j) : Set.range (cmp O V hV W hW j) ⊆ Set.range (PJ O V hV j).ι := by
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι]
  refine (mem_PJ O V hV j _).2 fun k => ⟨X.homOfLE (le_V V W hW j k) w, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← cmp_π O V hV W hW j k, Scheme.Hom.comp_apply]
def ss (j : Fin (n + 1) → ι) : (W j).toScheme ⟶ (PJ O V hV j).toScheme :=
  IsOpenImmersion.lift (PJ O V hV j).ι _ (hr3 O V hV W hW j)
theorem ss_ι (j) : ss O V hV W hW j ≫ (PJ O V hV j).ι = cmp O V hV W hW j :=
  IsOpenImmersion.lift_fac _ _ _
theorem ss_rr (j) : ss O V hV W hW j ≫ rr O V hV W hW j = 𝟙 _ := by
  rw [← cancel_mono (W j).ι, Category.assoc, rr_ι, ← Category.assoc, ss_ι, ← Category.assoc,
    cmp_base, Scheme.homOfLE_ι, Category.id_comp]
theorem rr_ss (j) : rr O V hV W hW j ≫ ss O V hV W hW j = 𝟙 _ := by
  rw [← cancel_mono (PJ O V hV j).ι, Category.assoc, ss_ι, rr_cmp, Category.id_comp]
instance cmp_open (j) : IsOpenImmersion (cmp O V hV W hW j) := by
  have : IsIso (ss O V hV W hW j) := ⟨rr O V hV W hW j, ss_rr .., rr_ss ..⟩
  rw [← ss_ι]
  infer_instance
theorem cmp_disj : Pairwise (Function.onFun Disjoint
    (fun j => Set.range (cmp O V hV W hW j))) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
    by_contra h
    push_neg at h
    exact hab (funext h)
  have e : Sigma.ι (fun j => (V j).toScheme) (b k) (X.homOfLE (le_V V W hW b k) v) =
      Sigma.ι (fun j => (V j).toScheme) (a k) (X.homOfLE (le_V V W hW a k) u) := by
    rw [← Scheme.Hom.comp_apply, ← cmp_π O V hV W hW b k, Scheme.Hom.comp_apply, hv,
      ← Scheme.Hom.comp_apply, cmp_π, Scheme.Hom.comp_apply]
  exact hk (congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp e)).symm
instance cmp_sigma_open : IsOpenImmersion (Sigma.desc (cmp O V hV W hW)) :=
  isOpenImmersion_sigmaDesc _ _ (cmp_disj O V hV W hW)
instance cmp_sigma_surj : Surjective (Sigma.desc (cmp O V hV W hW)) := by
  refine ⟨fun x => ?_⟩
  have hx : ∀ k, ∃ i, ∃ z, Sigma.ι (fun j => (V j).toScheme) i z =
      WidePullback.π (fun _ : Fin (n + 1) => cov O V hV) k x := by
    intro k
    obtain ⟨⟨i, z⟩, hz⟩ := (sigmaMk (fun j => (V j).toScheme)).surjective
      (WidePullback.π (fun _ : Fin (n + 1) => cov O V hV) k x)
    rw [sigmaMk_mk] at hz
    exact ⟨i, z, hz⟩
  choose j z hz using hx
  have hm : x ∈ PJ O V hV j := (mem_PJ O V hV j x).2 fun k => ⟨z k, hz k⟩
  let y : (PJ O V hV j).toScheme := ⟨x, hm⟩
  have key : (rr O V hV W hW j ≫ cmp O V hV W hW j) y = x := by
    rw [rr_cmp]
    exact (PJ O V hV j).ι_apply _
  refine ⟨(Sigma.ι (fun j => (W j).toScheme) j) (rr O V hV W hW j y), ?_⟩
  rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans key
instance cmp_sigma_iso : IsIso (Sigma.desc (cmp O V hV W hW)) :=
  (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩
end
end UpperTheory.Cb.RestrictionCovers
namespace UpperTheory.Cb.RestrictionCovers
open LateralTheory.E.CechSigmaProof LateralTheory.E.CechSigma_xy1Pf_Lev
end UpperTheory.Cb.RestrictionCovers


