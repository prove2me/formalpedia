-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hilb.isKTypeOf_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:48:39.742133+00:00
-- url     : https://prove2.me/submissions/539c26e5-d8bf-4c15-a27b-78217efbc147

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
import Theorems.hex_df.hex_38.Thm_GlobalTheory_CompanionTheory_Hilb_w_ne_zero
import Theorems.hex_df.hex_a7.Thm_GlobalTheory_CompanionTheory_Hilb_mem_datum_space_iff_range
import Theorems.hex_bd.hex_e7.Thm_GlobalTheory_CompanionTheory_Hilb_kmap_injective
import Theorems.hex_16.hex_9b.Thm_GlobalTheory_CompanionTheory_Hilb_isWtOn_transfer
import Theorems.hex_2d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_w_ne_zero
import Theorems.hex_82.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_range_toM
import Theorems.hex_de.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_eq_zero_of_datumEmbedding_eq_zero
import Theorems.hex_cd.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_datumEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
namespace GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
private theorem exists_toMK_eq_of_mem_Kset {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.REAL.Kset ε) :
    ∃ k : S7.KG ε, S7.toMK k = g := by
  have hg' : g ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ g * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * g := hg
  have h1 : g.conjTranspose * g = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hg'.1
  have hc : g * Jm ε = Jm ε * g := hg'.2
  have hU : inUJ ε g := by
    show g.conjTranspose * Jm ε * g = Jm ε
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hr : g ∈ Set.range (fun y : S7.UJ ε => S7.toM y) := by
    rw [S7.range_toM ε]
    exact hU
  obtain ⟨y, hy⟩ := hr
  have hy' : S7.toM y = g := hy
  refine ⟨⟨y, ?_⟩, hy'⟩
  show S7.toM y ∈ Kset ε
  rw [hy']
  exact hg
private theorem toMK_mem_Kset' (k : S7.KG ε) : S7.toMK k ∈ Formalism.REAL.Kset ε := k.2
end GlobalTheory.CompanionTheory.Hilb
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace GlobalTheory.CompanionTheory.Hilb
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ)
    (hD : Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) (lowK ε lam) (V1 ε Ψ)) (B : T.V →ₗ[ℂ] L2 ε)
    (hB : ∀ (k : S7.KG ε) (v : T.V), B (T.op k v) = rreg ε (S7.toMK k) (B v)) (hB0 : B ≠ 0) :
    Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) (lowK ε lam) (LinearMap.range B) := by
  have hinj := kmap_injective B hB hB0
  have hw := w_ne_zero T
  have hAapp : ∀ v, datumEmbeddingToL2 hP T.w v = uniformisationL2 ε Ψ T.w v := fun v => rfl
  have hAeq : ∀ (k : S7.KG ε) (v : T.V),
      datumEmbeddingToL2 hP T.w (T.op k v) = rreg ε (S7.toMK k) (datumEmbeddingToL2 hP T.w v) := by
    intro k v
    rw [hAapp, hAapp, rightRegular_datumEmbedding hP]
  have hAinj : Function.Injective (datumEmbeddingToL2 hP T.w) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact eq_zero_of_datumEmbedding_eq_zero hP hw hv
  obtain ⟨_, _, _, ⟨x, hxV, hx0, hxw⟩, hdom⟩ := hD
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro g hg y hy
    obtain ⟨k, rfl⟩ := exists_toMK_eq_of_mem_Kset hg
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hy
    exact LinearMap.mem_range.2 ⟨T.op k v, hB k v⟩
  · intro S' hS' hstab
    have hW : ∀ k : S7.KG ε, ∀ v ∈ S'.comap B, (T.τ k : T.V →L[ℂ] T.V) v ∈ S'.comap B := by
      intro k v hv
      show B (T.op k v) ∈ S'
      rw [hB]
      exact hstab _ (toMK_mem_Kset' k) (B v) hv
    rcases T.irred (S'.comap B) hW with h | h
    · left
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 (hS' hy)
      have hv : v ∈ S'.comap B := hy
      rw [h] at hv
      rw [(Submodule.mem_bot ℂ).1 hv, map_zero]
      exact Submodule.zero_mem _
    · right
      apply le_antisymm hS'
      intro y hy
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hy
      have hv : v ∈ S'.comap B := by rw [h]; trivial
      exact hv
  · obtain ⟨u, rfl⟩ := (mem_datum_space_iff_range hP x).1 hxV
    refine ⟨B u, LinearMap.mem_range.2 ⟨u, rfl⟩, ?_, ?_⟩
    · intro h0
      apply hx0
      have hu : u = 0 := hinj (by rw [h0, map_zero])
      rw [hu, ← hAapp, map_zero]
    · exact isWtOn_transfer hAeq hB hAinj hxw
  · intro μ y hy hne hwt
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hy
    refine hdom μ (datumEmbeddingToL2 hP T.w u) ((mem_datum_space_iff_range hP _).2 ⟨u, rfl⟩) ?_ ?_
    · intro h0
      apply hne
      have hu : u = 0 := hAinj (by rw [h0, map_zero])
      rw [hu, map_zero]
    · exact isWtOn_transfer hB hAeq hinj hwt
end GlobalTheory.CompanionTheory.Hilb
