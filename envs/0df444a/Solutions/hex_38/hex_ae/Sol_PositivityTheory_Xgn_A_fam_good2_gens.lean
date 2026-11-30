-- Prove2me | solution 1 for PositivityTheory.Xgn.A_fam_good2.gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:56:12.452132+00:00
-- url     : https://prove2.me/submissions/cec8e4c9-39f6-49a8-b46b-9ac5bb805604

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_de.hex_28.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelBundlesStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_49.hex_62.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFamConstr
import Definitions.hex_17.hex_bf.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ImageLatticeBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_c2.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SmulMemSpan
import Theorems.hex_c5.hex_fc.Thm_PositivityTheory_Xgn_A_fam_good2_spanOver_eq
import Theorems.hex_43.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_exists_dualBasis
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem
import Theorems.hex_4e.hex_59.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_fam_good2
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {V W : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup W] [Module Ω W]
namespace PositivityTheory.Xgn.A_fam_good2
theorem _root_.solution (R : Subalgebra o Ω) (hR : IsNoetherianRing R) {N : ℕ} {L₀ : AddSubgroup V}
    (h₀ : LocFree R N L₀) (f : V →ₗ[Ω] W) (hf : Function.Surjective f) (L : AddSubgroup W)
    (hst : ∀ a ∈ R, ∀ v ∈ L, a • v ∈ L) (hle : ∀ v ∈ L, ∃ e ∈ L₀, f e = v) {b : Ω} (hb : b ≠ 0)
    (hge : ∀ e ∈ L₀, b • f e ∈ L) :
    ∃ S : Finset W, L = spanOver R (S : Set W) ∧ Submodule.span Ω (S : Set W) = ⊤ := by
  classical
  let L₀' : Submodule R V := { L₀ with smul_mem' := fun a e he => h₀.1 a a.2 e he }
  let L' : Submodule R W := { L with smul_mem' := fun a e he => hst a a.2 e he }
  obtain ⟨k, φ, v, hφ, hv⟩ := LocFreeProj.exists_dualBasis (L := L₀') (r := N) h₀
  have hfg : (Submodule.span R (Set.range fun i => f (v i))).FG :=
    Submodule.fg_span (Set.finite_range _)
  have hL : L' ≤ Submodule.span R (Set.range fun i => f (v i)) := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := hle y hy
    rw [← hv e, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ (⟨φ i e, hφ i e he⟩ : R) (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨S, hS⟩ : L'.FG := hfg.of_le hL
  refine ⟨S, ?_, ?_⟩
  · rw [spanOver_eq, hS]
  · rw [eq_top_iff]
    intro y _
    obtain ⟨e, rfl⟩ := hf y
    rw [← hv e, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have h1 : b • f (v i) ∈ L' := hge _ (v i).2
    rw [← hS] at h1
    have h2 := Submodule.smul_mem _ b⁻¹ (Submodule.span_le_restrictScalars R Ω _ h1 :
      b • f (v i) ∈ Submodule.span Ω (S : Set W))
    rwa [inv_smul_smul₀ hb] at h2
end PositivityTheory.Xgn.A_fam_good2
