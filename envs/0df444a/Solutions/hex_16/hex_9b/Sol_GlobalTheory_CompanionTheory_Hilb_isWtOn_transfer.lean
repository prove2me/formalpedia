-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hilb.isWtOn_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:45:41.59654+00:00
-- url     : https://prove2.me/submissions/79431333-f129-4910-86d1-b556d743dcaf

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
import Theorems.hex_82.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_range_toM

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
theorem _root_.solution {A C : T.V →ₗ[ℂ] L2 ε}
    (hA : ∀ (k : S7.KG ε) (v : T.V), A (T.op k v) = rreg ε (S7.toMK k) (A v))
    (hC : ∀ (k : S7.KG ε) (v : T.V), C (T.op k v) = rreg ε (S7.toMK k) (C v))
    (hinj : Function.Injective A) {μ : Fin n → ℝ} {u : T.V}
    (h : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (rreg ε) μ (A u)) :
    Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (rreg ε) μ (C u) := by
  intro θ hθ
  obtain ⟨k, hk⟩ := exists_toMK_eq_of_mem_Kset hθ
  have hAu := h θ hθ
  rw [← hk] at hAu ⊢
  rw [← hA k u] at hAu
  have hku : T.op k u = Complex.exp (↑(∑ a, μ a * θ a) * Complex.I) • u :=
    hinj (by rw [hAu, map_smul])
  rw [← hC k u, hku, map_smul]
end GlobalTheory.CompanionTheory.Hilb
