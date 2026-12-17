-- Prove2me | solution 1 for SP4TauCeti.compressionHyp_of_cellCompressible
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T03:04:22.254039+00:00
-- url     : https://prove2.me/submissions/e5293576-8911-4bb5-a169-f36a893a2b76

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_1d.hex_86.Def_SP4Compression

set_option autoImplicit false

open scoped ContinuousMap unitInterval
open ContinuousMap Metric Set Topology Topology.RelCWComplex

universe v

theorem solution (Y : Type v) [TopologicalSpace Y] (y : Y)
    (hcell : SP4Compression.CellCompressible Y y) :
    ∀ n : ℕ, ∀ g : C(closedBall (0 : Fin n → ℝ) 1, Y),
      MapsTo g {z | (z : Fin n → ℝ) ∈ sphere 0 1} {y} →
        ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, Y),
          g.HomotopicRel g' {z | (z : Fin n → ℝ) ∈ sphere 0 1} ∧ range g' ⊆ {y} := by
  intro n g hg
  -- the affine homeomorphism `[-1,1]^n ≅ I^n`, coordinatewise `t ↦ (t+1)/2`
  have hcoord : ∀ z : closedBall (0 : Fin n → ℝ) 1, ∀ i, |(z : Fin n → ℝ) i| ≤ 1 := by
    intro z i
    have h1 : ‖(z : Fin n → ℝ)‖ ≤ 1 := by
      have := z.2
      rwa [mem_closedBall, dist_zero_right] at this
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (z : Fin n → ℝ) i).trans h1
  let e : C(closedBall (0 : Fin n → ℝ) 1, I^(Fin n)) :=
    { toFun := fun z i => ⟨((z : Fin n → ℝ) i + 1) / 2, by
          have := abs_le.mp (hcoord z i)
          linarith [this.1, this.2], by
          have := abs_le.mp (hcoord z i)
          linarith [this.1, this.2]⟩
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        refine Continuous.subtype_mk ?_ _
        exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2 }
  have hφmem : ∀ u : I^(Fin n), (fun i => 2 * (u i : ℝ) - 1) ∈ closedBall (0 : Fin n → ℝ) 1 := by
    intro u
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have h0 := (u i).2.1
    have h1 := (u i).2.2
    constructor <;> linarith
  let φ : C(I^(Fin n), closedBall (0 : Fin n → ℝ) 1) :=
    { toFun := fun u => ⟨fun i => 2 * (u i : ℝ) - 1, hφmem u⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun i => ?_
        fun_prop }
  have hφe : φ.comp e = ContinuousMap.id _ := by
    ext z i
    simp [φ, e]
    ring
  -- `g ∘ φ` is a generalized loop
  have hγ : g.comp φ ∈ GenLoop (Fin n) Y y := by
    intro u hu
    obtain ⟨i, hi⟩ := hu
    apply hg
    show (fun j => 2 * (u j : ℝ) - 1) ∈ sphere (0 : Fin n → ℝ) 1
    rw [mem_sphere, dist_zero_right]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs, abs_le]
      have h0 := (u j).2.1
      have h1 := (u j).2.2
      constructor <;> linarith
    · have := norm_le_pi_norm (fun j => 2 * (u j : ℝ) - 1) i
      rw [Real.norm_eq_abs] at this
      refine le_trans ?_ this
      rcases hi with hi | hi <;> simp [hi] <;> norm_num
  obtain ⟨⟨F⟩⟩ := hcell n ⟨g.comp φ, hγ⟩
  refine ⟨ContinuousMap.const _ y, ⟨?_⟩, ?_⟩
  · refine
      { toHomotopy :=
          (F.toHomotopy.compContinuousMap e).cast (by rw [ContinuousMap.comp_assoc, hφe]; rfl)
            (by ext; rfl)
        prop' := ?_ }
    intro t z hz
    have hz' : e z ∈ Cube.boundary (Fin n) := by
      have hz1 : ‖(z : Fin n → ℝ)‖ = 1 := by simpa using hz
      by_contra hne
      simp only [Cube.boundary, not_exists, not_or, Set.mem_ofPred_eq] at hne
      have hlt : ‖(z : Fin n → ℝ)‖ < 1 := by
        rw [pi_norm_lt_iff zero_lt_one]
        intro i
        rw [Real.norm_eq_abs, abs_lt]
        have hb := abs_le.mp (hcoord z i)
        have h0 : ((z : Fin n → ℝ) i + 1) / 2 ≠ 0 := fun h => (hne i).1 (Subtype.ext h)
        have h1 : ((z : Fin n → ℝ) i + 1) / 2 ≠ 1 := fun h => (hne i).2 (Subtype.ext h)
        constructor
        · rcases hb.1.lt_or_eq with h | h
          · exact h
          · exact absurd (by rw [← h]; norm_num) h0
        · rcases hb.2.lt_or_eq with h | h
          · exact h
          · exact absurd (by rw [h]; norm_num) h1
      exact hlt.ne hz1
    have := F.eq_fst t hz'
    simp only [Homotopy.cast, Homotopy.compContinuousMap] at *
    change F (t, e z) = g z
    rw [this]
    show g (φ (e z)) = g z
    rw [← ContinuousMap.comp_apply φ e, hφe]
    rfl
  · rintro _ ⟨z, rfl⟩
    rfl
