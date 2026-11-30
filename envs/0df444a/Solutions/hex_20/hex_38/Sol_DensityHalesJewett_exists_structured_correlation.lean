-- Prove2me | solution 1 for DensityHalesJewett.exists_structured_correlation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:51.678131+00:00
-- url     : https://prove2.me/submissions/119c4183-ddb4-4ff1-aab0-e675b64314e2

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_82.hex_30.Thm_DensityHalesJewett_exists_large_insensitive_intersection
public import Theorems.hex_c4.hex_ca.Thm_DensityHalesJewett_exists_dense_firstFailurePiece
public import Theorems.hex_7d.hex_d8.Thm_DensityHalesJewett_firstFailureFamily_facts
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_09.hex_b2.Thm_P2M_DensityHalesJewett_Parameters___le___div_six_21b0ff8b6ec6
public import Theorems.hex_cd.hex_4f.Thm_P2M_DensityHalesJewett_Parameters___le___sq_div_two_eb81ec7eaa84
public import Theorems.hex_5c.hex_15.Thm_P2M_DensityHalesJewett_Parameters___pos_cbbd8dd6ec1a
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) (m n : ℕ) (hm : 1 ≤ m)
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_large : insensitiveIntersectionDimension k δ ≤ m)
    (hn : manyLinesBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ))
    (hfree : IsLineFree A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      ∃ D : Fin k → Finset (Fin m → Fin (k + 1)),
        (∀ i, IsInsensitive i.castSucc (Fin.last k) (D i)) ∧
        Parameters.γ k δ ≤ ((IsInsensitive.intersection D).dens : ℝ) ∧
        (δ + Parameters.γ k δ) * ((IsInsensitive.intersection D).dens : ℝ) ≤
          ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ) := by
  classical
  by_cases hlarge : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ + Parameters.η k δ ^ 2 / 2 ≤ (Subspace.relativeDensity V A : ℝ)
  · obtain ⟨V, hV⟩ := hlarge
    let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    let : DecidableEq (Fin m → Fin (k + 1)) := Classical.decEq _
    let D := fun _ : Fin k ↦ (Finset.univ : Finset (Fin m → Fin (k + 1)))
    have hD : IsInsensitive.intersection D = Finset.univ := by
      simpa only [IsInsensitive.intersection, D] using
        (Finset.inf_const (s := (Finset.univ : Finset (Fin k))) Finset.univ_nonempty
          (Finset.univ : Finset (Fin m → Fin (k + 1))))
    refine ⟨V, D, ?_, ?_, ?_⟩
    · intro i x y _
      simp only [D, Finset.mem_univ]
    · rw [hD]
      norm_num
      nlinarith [Parameters.η_le_δ_div_six k δ,
        Parameters.γ_le_η_sq_div_two k δ, Parameters.η_pos hk hδ₀,
        sq_nonneg (1 - Parameters.η k δ)]
    · rw [hD]
      norm_num
      change δ + Parameters.γ k δ ≤ (Subspace.relativeDensity V A : ℝ)
      linarith [Parameters.γ_le_η_sq_div_two k δ]
  · have hsmall : ∀ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
        (Subspace.relativeDensity V A : ℝ) < δ + Parameters.η k δ ^ 2 / 2 := by
      intro V
      exact lt_of_not_ge fun hV ↦ hlarge ⟨V, hV⟩
    obtain ⟨V, C, hC, hweighted, houtside⟩ :=
      exists_large_insensitive_intersection hk hDHJ m n hm δ hδ₀ hδ₁ hm_large hn A hA
        hfree hsmall
    obtain ⟨i, hidense, hicorrelation⟩ :=
      exists_dense_firstFailurePiece hk hδ₀ hδ₁ (pullback V A) C hweighted
        houtside
    obtain ⟨hD, hintersection, _, _⟩ := firstFailureFamily_facts C hC i
    refine ⟨V, firstFailureFamily C i, hD, ?_, ?_⟩
    · rw [hintersection]
      exact hidense
    · rw [hintersection]
      exact hicorrelation
end DensityHalesJewett
