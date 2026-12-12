-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P20.orthogonal_representation_independence
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:54:25.943299+00:00
-- url     : https://prove2.me/submissions/453c0fbf-b673-4a00-896c-177918fc642d

import Definitions.hex_60.hex_88.Def_QAlgorithms_Papers_Independent_Intakethird100_P20

noncomputable section

open QAlgorithms.Papers.Independent.Intakethird100.P20
open QAlgorithms.Papers.Independent.Next46.P33 (Projection)

universe u

namespace OrthogonalRepresentationProof

open scoped Classical

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {R : VonNeumannAlgebra H}

private theorem le_iff_projection_mul {a b : Projection R} :
    a ≤ b ↔ b.val * a.val = a.val :=
  a.property.2.le_iff_mul_eq_right b.property.2

private def projectionProduct
    (hcomm : ∀ a b : R.toStarSubalgebra, a * b = b * a) (a b : Projection R) : Projection R :=
  ⟨a.val * b.val, R.mul_mem a.property.1 b.property.1,
    a.property.2.mul b.property.2
      (congrArg Subtype.val (hcomm ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩))⟩

private theorem projectionProduct_le_left
    (hcomm : ∀ a b : R.toStarSubalgebra, a * b = b * a) (a b : Projection R) :
    projectionProduct hcomm a b ≤ a := by
  apply le_iff_projection_mul.mpr
  change a.val * (a.val * b.val) = a.val * b.val
  rw [← mul_assoc, a.property.2.isIdempotentElem.eq]

private theorem projectionProduct_le_right
    (hcomm : ∀ a b : R.toStarSubalgebra, a * b = b * a) (a b : Projection R) :
    projectionProduct hcomm a b ≤ b := by
  apply ((projectionProduct hcomm a b).property.2.le_iff_mul_eq_left b.property.2).mpr
  change (a.val * b.val) * b.val = a.val * b.val
  rw [mul_assoc, b.property.2.isIdempotentElem.eq]

private theorem le_projectionProduct
    (hcomm : ∀ a b : R.toStarSubalgebra, a * b = b * a) {a b d : Projection R}
    (ha : d ≤ a) (hb : d ≤ b) : d ≤ projectionProduct hcomm a b := by
  apply le_iff_projection_mul.mpr
  change (a.val * b.val) * d.val = d.val
  rw [mul_assoc, le_iff_projection_mul.mp hb, le_iff_projection_mul.mp ha]

/-- A projection outside a quasipoint has zero product with some member. -/
private theorem exists_orthogonal_member
    (hcomm : ∀ a b : R.toStarSubalgebra, a * b = b * a)
    (B : StoneSpectrum (Projection R)) {p : Projection R} (hp : p ∉ B.val) :
    ∃ a ∈ B.val, p.val * a.val = 0 := by
  classical
  by_contra! h
  let C : Set (Projection R) := {d | ∃ a ∈ B.val, projectionProduct hcomm p a ≤ d}
  have hBC : B.val ⊆ C :=
    fun a ha => ⟨a, ha, projectionProduct_le_right hcomm p a⟩
  have hC : IsFilterBase C := by
    refine ⟨B.prop.1.1.mono hBC, ?_, ?_⟩
    · rintro ⟨a, ha, hle⟩
      have hle' : (projectionProduct hcomm p a).val ≤ 0 := hle
      exact h a ha (le_antisymm hle' (projectionProduct hcomm p a).property.2.nonneg)
    · rintro d ⟨a, ha, had⟩ e ⟨b, hb, hbe⟩
      obtain ⟨r, hr, hra, hrb⟩ := B.prop.1.2.2 a ha b hb
      have hrle := projectionProduct_le_right hcomm p r
      have hple := projectionProduct_le_left hcomm p r
      exact ⟨projectionProduct hcomm p r, ⟨r, hr, le_rfl⟩,
        (le_projectionProduct hcomm hple (hrle.trans hra)).trans had,
        (le_projectionProduct hcomm hple (hrle.trans hrb)).trans hbe⟩
  obtain ⟨a, ha⟩ := B.prop.1.1
  have hpC : p ∈ C := ⟨a, ha, projectionProduct_le_left hcomm p a⟩
  exact hp (B.prop.2 C hC hBC ▸ hpC)

/-- Below a common member of the quasipoint, each summand has its indicated value. -/
private theorem exists_restriction
    (hcomm : ∀ a b : R.toStarSubalgebra, a * b = b * a)
    (B : StoneSpectrum (Projection R)) {n : ℕ} (p : Fin n → Projection R) :
    ∃ a ∈ B.val, ∀ r : Projection R, r ≤ a → ∀ i,
      (p i).val * r.val = if p i ∈ B.val then r.val else 0 := by
  classical
  suffices ∀ s : Finset (Fin n), ∃ a ∈ B.val, ∀ r : Projection R, r ≤ a → ∀ i ∈ s,
      (p i).val * r.val = if p i ∈ B.val then r.val else 0 by
    obtain ⟨a, ha, h⟩ := this Finset.univ
    exact ⟨a, ha, fun r hr i => h r hr i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := B.prop.1.1
    exact ⟨a, ha, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a, ha, h⟩ := ih
    have hi : ∃ b ∈ B.val, ∀ r : Projection R, r ≤ b →
        (p i).val * r.val = if p i ∈ B.val then r.val else 0 := by
      by_cases hpi : p i ∈ B.val
      · exact ⟨p i, hpi, fun r hr => by rw [if_pos hpi, le_iff_projection_mul.mp hr]⟩
      · obtain ⟨b, hb, hb0⟩ := exists_orthogonal_member hcomm B hpi
        refine ⟨b, hb, fun r hr => ?_⟩
        calc
          (p i).val * r.val = (p i).val * (b.val * r.val) :=
            congrArg ((p i).val * ·) (le_iff_projection_mul.mp hr).symm
          _ = 0 := by rw [← mul_assoc, hb0, zero_mul]
          _ = _ := (if_neg hpi).symm
    obtain ⟨b, hb, hb'⟩ := hi
    obtain ⟨d, hd, hda, hdb⟩ := B.prop.1.2.2 a ha b hb
    refine ⟨d, hd, fun r hr j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hb' r (hr.trans hdb)
    · exact h r (hr.trans hda) j hj

private theorem restrict_spectral_sum
    (B : StoneSpectrum (Projection R)) {n : ℕ} (c : Fin n → ℂ) (p : Fin n → Projection R)
    (r : Projection R) (hr : ∀ i, (p i).val * r.val = if p i ∈ B.val then r.val else 0) :
    (∑ i, c i • (p i).val) * r.val = spectralSumFunction c p B • r.val := by
  classical
  rw [Finset.sum_mul]
  unfold spectralSumFunction
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, hr]
  by_cases hi : p i ∈ B.val <;> simp [hi]

end OrthogonalRepresentationProof

open OrthogonalRepresentationProof

theorem solution {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H)
    (hcomm : ∀ a b : R.toStarSubalgebra, a * b = b * a) (x : R.toStarSubalgebra)
    {m n : ℕ} (b : Fin m → ℂ) (p : Fin m → Projection R)
    (c : Fin n → ℂ) (q : Fin n → Projection R)
    (hp : IsOrthogonalRepresentation x b p) (hq : IsOrthogonalRepresentation x c q) :
    spectralSumFunction b p = spectralSumFunction c q := by
  funext B
  obtain ⟨a, ha, hap⟩ := exists_restriction hcomm B p
  obtain ⟨d, hd, hdq⟩ := exists_restriction hcomm B q
  obtain ⟨r, hr, hra, hrd⟩ := B.prop.1.2.2 a ha d hd
  have hr0 : r.val ≠ 0 := fun hz => B.prop.1.2.1 ((Subtype.ext hz : r = ⊥) ▸ hr)
  apply smul_left_injective ℂ hr0
  calc
    spectralSumFunction b p B • r.val = (x : H →L[ℂ] H) * r.val :=
      (restrict_spectral_sum B b p r (hap r hra)).symm.trans
        (congrArg (· * r.val) hp.2.2.symm)
    _ = spectralSumFunction c q B • r.val :=
      (congrArg (· * r.val) hq.2.2).trans (restrict_spectral_sum B c q r (hdq r hrd))
