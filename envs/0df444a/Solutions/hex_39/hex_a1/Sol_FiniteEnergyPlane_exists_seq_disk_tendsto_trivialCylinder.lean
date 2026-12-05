-- Prove2me | solution 1 for FiniteEnergyPlane.exists_seq_disk_tendsto_trivialCylinder
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:14:00.023897+00:00
-- url     : https://prove2.me/submissions/99690831-6c56-4a46-84ff-97fea6521377
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_f3.hex_23.Thm_FiniteEnergyPlane_exists_seq_embeddedHoloDisk_noncompact
import Theorems.hex_ed.hex_c6.Thm_FiniteEnergyPlane_exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero
import Theorems.hex_4d.hex_d9.Thm_FiniteEnergyPlane_exists_subseq_tendsto_puncturedDisk



/-! Sketch of `exists_seq_disk_tendsto_trivialCylinder` (Hryniewicz 2014, Thm 3.7) over the milestone
`exists_subseq_tendsto_puncturedDisk` and the children `exists_seq_embeddedHoloDisk_noncompact`,
`exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero`. -/
namespace FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_seq_disk_tendsto_trivialCylinder_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (hJe : ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
      IsDiskCurve H J e z₀ (closedBall 0 1) Γ u → IsEmbeddedOnDisk Γ u →
      0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
      ¬ ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u₀)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x) :
    ∃ u : ℕ → ℂ → V 1, (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x) ∧
      TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0} := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hi : Complex.I ∈ sphere (0 : ℂ) 1 := by simp
  have hm1 : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have h1i : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.im h
  have hi1 : Complex.I ≠ -1 := fun h => by simpa using congrArg Complex.im h
  have h11 : (1 : ℂ) ≠ -1 := by norm_num
  obtain ⟨K, hK, hK₁, hK₀, u, c, hu, hc, hdisu, hl, hnc⟩ :=
    exists_seq_embeddedHoloDisk_noncompact H hH J hJ P hP e z₀ he u₀ hu₀ hdis 1 Complex.I (-1)
      h1 hi hm1 h1i hi1 h11
  have mono : ∀ {A B : Set ℂ} {Γ : Finset ℂ} {w : ℂ → V 1}, A ⊆ B →
      IsDiskCurve H J e z₀ A Γ w → IsDiskCurve H J e z₀ B Γ w := by
    rintro A B Γ w hAB ⟨h₁, h₂, h₃, h₄, h₅, c, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, c, fun t => ⟨hAB (h₆ t).1, (h₆ t).2⟩, h₇⟩
  have huK : ∀ n, IsEmbeddedHoloDisk H J e z₀ K (u n) := by
    intro n
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, -⟩, hemb⟩ := hu n
    exact ⟨⟨h₁, h₂, h₃, h₄, h₅, c n, hc n⟩, hemb⟩
  obtain ⟨φ, hφ, Γ, v, hv, hconv, hends, hdich⟩ :=
    exists_subseq_tendsto_puncturedDisk H hH J hJ P hP e z₀ he C hC hnd K hK hK₁ hK₀ 1 Complex.I (-1)
      h1 hi hm1 h1i hi1 h11 u c huK hc hl
  have hvB : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v := mono hK₁ hv
  by_cases h0 : dlambdaEnergy H (ball 0 1 \ Γ) v = 0
  · exact exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero H hH J hJ P hP e z₀ he
      (fun n => u (φ n)) (fun n => hu (φ n)) (fun n => hdisu (φ n)) Γ v hvB hconv
      (fun z hz => by obtain ⟨Q, -, hQ⟩ := hends z hz; exact ⟨Q, hQ⟩) h0
  · have hemb : IsEmbeddedOnDisk Γ v := hdich.resolve_left h0
    rcases Γ.eq_empty_or_nonempty with hΓ | hΓ
    · subst hΓ
      exact absurd (by simpa using hconv) (hnc φ hφ v ⟨hvB, hemb⟩)
    · exact absurd hends (hJe Γ v hΓ hvB hemb (pos_iff_ne_zero.2 h0))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (hJe : ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
      IsDiskCurve H J e z₀ (closedBall 0 1) Γ u → IsEmbeddedOnDisk Γ u →
      0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
      ¬ ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u₀)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x) :
    ∃ u : ℕ → ℂ → V 1, (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x) ∧
      TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0} :=
  exists_seq_disk_tendsto_trivialCylinder_aux H hH J hJ P hP e z₀ he C hC hnd hJe u₀ hu₀ hdis
