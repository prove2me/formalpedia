-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigRank.finrank_eigSp_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:51:14.153135+00:00
-- url     : https://prove2.me/submissions/68a20829-2bf3-4919-b89a-7a1c579ad229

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
import Theorems.hex_59.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_finrank_conj
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6d.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Chart_finrank_eig_bc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
theorem _root_.solution : ∀ (k k' : Type) [Field k] [Field k'] [Algebra k k'] (O : Type) [CommRing O] (V V' : Type) [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k' V'] (n : ℕ) (b : Module.Basis (Fin n) k V) (j : V →+ V'), (∀ (a : k) e, j (a • e) = algebraMap k k' a • j e) → LinearIndependent k' (fun i => j (b i)) → Submodule.span k' (Set.range fun i => j (b i)) = ⊤ → ∀ (ρ : O →+* Module.End k V) (ρ' : O →+* Module.End k' V'), (∀ a e, ρ' a (j e) = j (ρ a e)) → ∀ σ : O →+* k, Module.finrank k (eigSp ρ σ) = Module.finrank k' (eigSp ρ' ((algebraMap k k').comp σ)) := by
  intro k k' _ _ _ O _ V V' _ _ _ _ n b j hjs hli hsp ρ ρ' hc σ
  let bL : Module.Basis (Fin n) k' V' := Module.Basis.mk hli hsp.ge
  have hbL : ∀ i, bL i = j (b i) := fun i => by simp [bL]
  have hsymm : ∀ c : Fin n → k, bL.equivFun.symm (algebraMap k k' ∘ c) = j (b.equivFun.symm c) := by
    intro c
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hjs, hbL]; rfl
  have hfwd : ∀ e, bL.equivFun (j e) = algebraMap k k' ∘ b.equivFun e := by
    intro e
    have h := hsymm (b.equivFun e)
    rw [LinearEquiv.symm_apply_apply] at h
    rw [← h, LinearEquiv.apply_symm_apply]
  have hL : ∀ a (c : Fin n → k),
      (bL.equivFun.toLinearMap ∘ₗ ρ' a ∘ₗ bL.equivFun.symm.toLinearMap) (algebraMap k k' ∘ c) =
      algebraMap k k' ∘ (b.equivFun.toLinearMap ∘ₗ ρ a ∘ₗ b.equivFun.symm.toLinearMap) c := by
    intro a c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hsymm, hc, hfwd]
  have h := ReciprocityTheory.ChartRestriction.G.Chart.finrank_eig_bc _ _ hL (fun a => σ a)
  rw [finrank_conj b.equivFun (fun a => ρ a) (fun a => σ a)] at h
  have h' := finrank_conj bL.equivFun (fun a => ρ' a) (fun a => algebraMap k k' (σ a))
  exact h.trans h'
end GlobalTheory.CompanionTheory.Ar.EigRank
