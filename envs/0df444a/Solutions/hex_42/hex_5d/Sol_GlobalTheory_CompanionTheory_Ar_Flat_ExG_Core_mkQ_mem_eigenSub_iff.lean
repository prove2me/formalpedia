-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.mkQ_mem_eigenSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:59:26.001012+00:00
-- url     : https://prove2.me/submissions/1b419c52-b2e6-4829-be31-3da45e5fac08

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
import Theorems.hex_c2.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_filSpace_kerFil
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_Div_kerFil
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]
variable [Fintype S] [DecidableEq S] [Module w.valuationSubring W]
  [IsScalarTower w.valuationSubring C W]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
theorem _root_.solution (a : S → w.valuationSubring) (ha : Function.Injective a) (N : ℕ)
    (g : S → (Fin N → C) →ₗ[C] W) (τ : S) (L : Submodule w.valuationSubring W)
    (hind : ∀ f : S → Fin N → C, ∑ s, g s (f s) = 0 → ∀ s, g s (f s) = 0)
    (hL : ∀ y, y ∈ L ↔ y ∈ LinearMap.range (g τ) ∧ ∃ f ∈ freeLattice a N, ∑ s, g s (f s) = y)
    (z : Fin N → C) :
    (filSpace (kerFil a N g) τ).mkQ z ∈ eigenSub (lie (freeLattice a N) (kerFil a N g)) τ ↔
      g τ z ∈ L := by
  have hfs : ∀ (s : S) (x : Fin N → C), (filSpace (kerFil a N g) s).mkQ x = 0 ↔ g s x = 0 := by
    intro s x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, filSpace_kerFil a ha N g s,
      LinearMap.mem_ker]
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    have hs : ∀ s, s ≠ τ → g s (f s) = 0 := by
      intro s hs
      have h1 := congrFun e s
      rw [LinearMap.single_apply, Pi.single_eq_of_ne hs] at h1
      exact (hfs s _).1 h1
    have hτ : g τ (f τ) = g τ z := by
      have h1 := congrFun e τ
      rw [LinearMap.single_apply, Pi.single_eq_same] at h1
      have h2 : (filSpace (kerFil a N g) τ).mkQ (f τ - z) = 0 := by
        rw [map_sub, sub_eq_zero]; exact h1
      have h3 := (hfs τ _).1 h2
      rwa [map_sub, sub_eq_zero] at h3
    rw [hL]
    refine ⟨⟨z, rfl⟩, f, hf, ?_⟩
    rw [Finset.sum_eq_single τ (fun s _ h => hs s h) (by simp), hτ]
  · intro h
    obtain ⟨-, f, hf, e⟩ := (hL _).1 h
    have hu : ∀ s, g s (Function.update f τ (f τ - z) s) =
        g s (f s) - if s = τ then g τ z else 0 := by
      intro s
      by_cases hs : s = τ
      · subst hs; simp
      · simp [hs]
    have h0 := hind (Function.update f τ (f τ - z)) (by
      simp only [hu]
      rw [Finset.sum_sub_distrib, e]
      simp)
    refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨f, hf, funext fun s => ?_⟩)
    by_cases hs : s = τ
    · subst hs
      have h1 := h0 s
      rw [hu, if_pos rfl] at h1
      have h2 : (filSpace (kerFil a N g) s).mkQ (f s - z) = 0 := (hfs s _).2 (by rw [map_sub]; exact h1)
      rw [map_sub, sub_eq_zero] at h2
      rw [LinearMap.single_apply, Pi.single_eq_same]
      exact h2
    · have h1 := h0 s
      rw [hu, if_neg hs, sub_zero] at h1
      rw [LinearMap.single_apply, Pi.single_eq_of_ne hs]
      exact (hfs s _).2 h1
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
