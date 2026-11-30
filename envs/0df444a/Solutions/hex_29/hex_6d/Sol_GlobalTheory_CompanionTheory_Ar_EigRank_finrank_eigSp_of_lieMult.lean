-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigRank.finrank_eigSp_of_lieMult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:52:07.399611+00:00
-- url     : https://prove2.me/submissions/f4e26398-7246-4a61-8b13-5c13afc2be08

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraSide
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Theorems.hex_d9.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_pt_sum
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigRank
namespace GlobalTheory.CompanionTheory.Ar.EigRank
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (k : Type) [Field k] (t : Sp k ⟶ S) (O : Type) [CommRing O] (act : OAct O G) (τ : O →+* k) (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] (M : LieModel G t V) (ρ : O →+* Module.End k V), M.IsActOf act.act ρ → LieMult act t τ n → Module.finrank k (eigSp ρ τ) = n := by
  intro S G _ k _ t O _ act τ n V _ _ M ρ hact hL
  obtain ⟨v, hv, huq⟩ := hL
  have mem : ∀ e, e ∈ eigSp ρ τ ↔ ∀ a, ρ a e = τ a • e := by
    intro e
    simp [eigSp, Submodule.mem_iInf, sub_eq_zero]
  have eig : ∀ e, IsLieEigen act t τ (M.pt e) ↔ e ∈ eigSp ρ τ := by
    intro e
    rw [mem]
    constructor
    · intro h a
      apply M.inj
      apply Over.OverMorphism.ext
      rw [hact a e]
      exact (h.2 a).trans (M.smul (τ a) e).symm
    · intro h
      refine ⟨M.tan e, fun a => ?_⟩
      rw [← hact a e, h a]
      exact M.smul (τ a) e
  choose e he using fun i => M.onto (v i) (hv i).1
  have heW : ∀ i, e i ∈ eigSp ρ τ := fun i => (eig _).1 (by rw [he]; exact hv i)
  have hsat : ∀ c : Fin n → k, ∃ u : Fin n → (epsPt t ⟶ G),
      (∀ i, (u i).left = spMap (epsScale (c i)) ≫ (v i).left) ∧
        M.pt (∑ i, c i • e i) = (List.ofFn u).prod := by
    intro c
    refine ⟨fun i => M.pt (c i • e i), fun i => ?_, pt_sum M _⟩
    rw [← he i]
    exact M.smul (c i) (e i)
  have hsum : ∀ c : Fin n → k, (∑ i, c i • e i) ∈ eigSp ρ τ := fun c =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (heW i)
  have hli : LinearIndependent k e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := hsat g
    rw [hg] at h1
    have h2 := hsat 0
    have z : ∑ i, (0 : Fin n → k) i • e i = 0 := by simp
    rw [z] at h2
    have h0 := (huq _ ((eig 0).2 (Submodule.zero_mem _))).unique h1 h2
    exact fun i => congrFun h0 i
  have hspan : eigSp ρ τ = Submodule.span k (Set.range e) := by
    apply le_antisymm
    · intro y hy
      obtain ⟨c, ⟨u, hu, hw⟩, -⟩ := huq _ ((eig y).2 hy)
      have hu' : u = fun i => M.pt (c i • e i) := by
        funext i
        apply Over.OverMorphism.ext
        rw [hu i, ← he i]
        exact (M.smul (c i) (e i)).symm
      have : y = ∑ i, c i • e i := by
        apply M.inj
        rw [hw, hu']
        exact (pt_sum M _).symm
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact heW i
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
end GlobalTheory.CompanionTheory.Ar.EigRank
